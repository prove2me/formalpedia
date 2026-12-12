-- Prove2me | Theorems.hex_76.hex_67.Thm_MvPolynomial_exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero
-- name    : MvPolynomial.exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T06:51:44.676097+00:00
-- url     : https://prove2.me/theorems/766772d5-369c-5836-b1f1-cf62eced740d
-- title:
--   An auxiliary multihomogeneous polynomial with controlled derivatives
-- statement:
--   Let $K$ be a number field, with $N\ge2$ coordinates in each of $b\ge1$ blocks. Fix a nonempty finite index set $S$ and invertible matrices $A_v\in\mathrm{GL}_N(K)$ for $v\in S$. Suppose $\eta>0$ and
--
--   $$
--   4\log(2N|S|)<N(N+1)\eta^2 b.
--   $$
--
--   There are real constants $C_2,C_3$ and a natural threshold $D_0$ such that, for every tuple of block degrees $d=(d_h)$ with $d_h\ge D_0$ for all $h$, there is a nonzero polynomial $P$ multihomogeneous of block degrees $d$. Its logarithmic height is at most $C_2\sum_h d_h$. For every $v$ and every Hasse derivative order $I$, the polynomial $P_{v,I}$ obtained by applying the Hasse derivative of order $I$ and then substituting $A_v^{-1}$ in each block has logarithmic height at most $C_3\sum_h d_h$.
--
--   If $\sum_h(\sum_i I_{hi})/d_h\le b\eta$, the coefficient of a monomial of exponent $J$ in $P_{v,I}$ is zero whenever some coordinate $i$ satisfies
--
--   $$
--   \sum_h \frac{J_{hi}}{d_h}\le \frac bN-2b\eta
--   \qquad\text{or}\qquad
--   \sum_h \frac{J_{hi}}{d_h}\ge \frac bN+2(N-1)b\eta.
--   $$
-- source:
--   Ralf Stephan, Subspace Theorems, MvPolynomial.exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero, https://github.com/rwst/Subspace-Theorems/blob/c98e05fbc89b07c4fca5f45e9a1d0bf7ac97c0ba/DiophantineApproximation/SubspaceAuxiliary.lean (Apache 2.0). Adapted to Lean 4.33.1 with the imported height definitions. Part of the proof of the integer-vector subspace theorem https://prove2.me/theorems/fce873f8-d594-4fb4-8f8a-e6c58c6ee72d.

import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data

set_option autoImplicit false

section

open Finset Height AdmissibleAbsValues Real

namespace MvPolynomial

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

section Milestone

variable [NumberField K]

omit [DecidableEq κ]

theorem exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero
    [Nonempty ι] [Nonempty κ] {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {S : Type*} [Fintype S] [Nonempty S] (A : S → Matrix ι ι K) (hA : ∀ v, IsUnit (A v).det)
    {η : ℝ} (hη : 0 < η)
    (hm : 4 * Real.log (2 * ((n : ℝ) + 1) * Fintype.card S)
      < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ) :
    ∃ C₂ C₃ : ℝ, ∃ D₀ : ℕ, ∀ d : κ → ℕ, (∀ h, D₀ ≤ d h) →
      ∃ P : MvPolynomial (κ × ι) K, P ≠ 0 ∧ IsMultiHomogeneous d P ∧
        P.logHeight ≤ C₂ * ∑ h, (d h : ℝ) ∧
        (∀ (v : S) (I : κ × ι →₀ ℕ),
          (blockSubst (A v)⁻¹ (hasseDeriv I P)).logHeight ≤ C₃ * ∑ h, (d h : ℝ)) ∧
        ∀ (v : S) (I J : κ × ι →₀ ℕ),
          ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η →
          (∃ i, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
                ≤ Fintype.card κ / ((n : ℝ) + 1) - 2 * Fintype.card κ * η ∨
              Fintype.card κ / ((n : ℝ) + 1) + 2 * (n : ℝ) * Fintype.card κ * η
                ≤ ∑ h, (J (h, i) : ℝ) / (d h : ℝ)) →
          (blockSubst (A v)⁻¹ (hasseDeriv I P)).coeff J = 0 := by sorry

end Milestone

end MvPolynomial

end
