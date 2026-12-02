/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import FormalConjecturesUtil

/-!
# Exponentials of $\sum_{n \ge 1} q^{n^m} x^n / n$

The sequence lists the coefficients of $\exp\left(\sum_{n \ge 1} 2^{n^3} x^n / n\right)$.
Paul D. Hanna conjectured that $\exp\left(\sum_{n \ge 1} q^{n^m} x^n / n\right)$ has integer
coefficients for all nonnegative integers $q$ and $m$. Sela Fried proved this [Fr25].

*References:*
- [A158110](https://oeis.org/A158110), Paul D. Hanna, 2009.
- [Fr25] Sela Fried, [Proof of a conjecture stated in A158110](https://oeis.org/A158110/a158110.pdf),
  2025.
- [Fr26] Sela Fried, [Further proofs of conjectures from the OEIS](https://arxiv.org/abs/2607.24832),
  arXiv:2607.24832, 2026.
-/

@[expose] public section

namespace OeisA158110

open PowerSeries

/-- The series $\sum_{n \ge 1} q^{n^m} x^n / n$ over $\mathbb{Q}$. The sum starts at $n = 1$,
so the exponent $n^m$ is at least $1$ and $0^0$ never occurs. -/
noncomputable def logSeries (q m : ℕ) : ℚ⟦X⟧ :=
  mk fun n => if n = 0 then 0 else (q : ℚ) ^ (n ^ m) / n

/-- The coefficients of $\exp\left(\sum_{n \ge 1} 2^{n^3} x^n / n\right)$, the sequence A158110.
`subst L (exp ℚ)` is the composition $\exp \circ L$. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n (subst (logSeries 2 3) (exp ℚ))

@[category test, AMS 5 11]
theorem a_0 : a 0 = 1 := by
  sorry

@[category test, AMS 5 11]
theorem a_1 : a 1 = 2 := by
  have hc : constantCoeff (logSeries 2 3) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [logSeries]
  have hs := HasSubst.of_constantCoeff_zero' hc
  obtain ⟨M, hM⟩ := (PowerSeries.X_dvd_iff).mpr hc
  unfold a
  rw [coeff_subst' hs, finsum_eq_single _ 1]
  · simp [logSeries, coeff_exp]
  · intro d hd
    rcases Nat.lt_or_ge d 2 with h | h
    · interval_cases d <;> simp_all
    · simp only [hM, mul_pow, coeff_X_pow_mul']
      rw [if_neg (by omega), smul_zero]

@[category test, AMS 5 11]
theorem a_2 : a 2 = 130 := by
  have hc : constantCoeff (logSeries 2 3) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [logSeries]
  have hL : HasSubst (logSeries 2 3) := HasSubst.of_constantCoeff_zero' hc
  have hX : X ∣ logSeries 2 3 := X_dvd_iff.mpr hc
  have hz : ∀ d, 3 ≤ d → coeff 2 (logSeries 2 3 ^ d) = 0 := fun d hd =>
    X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX d) 2 (by omega)
  have h1 : coeff 2 (logSeries 2 3) = 128 := by simp [logSeries]; norm_num
  have h2 : coeff 2 (logSeries 2 3 ^ 2) = 4 := by
    rw [pow_two, coeff_mul]
    simp [Finset.Nat.sum_antidiagonal_succ, logSeries]
    norm_num
  unfold a
  rw [coeff_subst' hL, finsum_eq_sum_of_support_subset _ (s := Finset.range 3)]
  · simp [Finset.sum_range_succ, h1, h2, coeff_exp, Nat.factorial]
    norm_num
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hd (by simp [hz d (by omega)])

/--
"Conjecture: given q and m are nonnegative integers, then exp( Sum_{n>=1} q^(n^m)*x^n/n ) is a
power series in x with integer coefficients."
- Paul D. Hanna, Mar 19 2009.

Proved by Sela Fried [Fr25]. The case $m = 0$ gives $(1 - x)^{-q}$, and $q = 0$ gives $1$.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-14-000003"]
theorem conjecture (q m n : ℕ) : ∃ z : ℤ, coeff n (subst (logSeries q m) (exp ℚ)) = z := by
  sorry

end OeisA158110
