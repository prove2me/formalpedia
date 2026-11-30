-- Prove2me | Theorems.hex_55.hex_3d.Thm_Nikodym_LowerBound_sum_coeff_le_of_components
-- name    : Nikodym.LowerBound.sum_coeff_le_of_components
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:18.687817+00:00
-- url     : https://prove2.me/theorems/553dfc48-13fc-5d16-9538-a8f50275d038
-- title:
--   Lower Bound: sum coeff le of components
-- statement:
--   Blueprint B02: **degree sum over the components of a hypersurface section.** Let `Q₀` be a
--   homogeneous prime of `MvPolynomial (Fin N) K` (`K` infinite) of quotient dimension `n + 2`, `G ∉ Q₀`
--   a form of degree `e`, and `𝒬` a finset of homogeneous primes of quotient dimension `n + 1`
--   containing `Q₀ ⊔ (G)`. If the homogeneous Hilbert functions of `Q₀` and of the `Q ∈ 𝒬` are
--   eventually given by polynomials `p₀` (of degree `≤ n + 1`) and `p Q` (of degree `≤ n`), then
--   `∑_{Q ∈ 𝒬} (p Q).coeff n ≤ e * (n + 1) * p₀.coeff (n + 1)`.
--
--   For large `t`, `∑_Q p_Q(t) = ∑_Q homHilbert Q t ≤ homHilbert (⨅ 𝒬) t + C (t + n - 1).choose (n - 1)`
--   (B02(iii)) `≤ homHilbert (Q₀ ⊔ (G)) t + …` (`homHilbert_anti`) `= p₀(t) - p₀(t - e) + …` (B01);
--   compare the coefficients of `X ^ n` (`Polynomial.coeff_le_coeff_of_eventually_le`,
--   `Polynomial.coeff_sub_comp_X_sub_C`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L293-L343
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L293-L343

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}

theorem Nikodym.LowerBound.sum_coeff_le_of_components [Infinite K] {n : ℕ} (hn : 1 ≤ n)
    {Q₀ : Ideal (MvPolynomial (Fin N) K)} [Q₀.IsPrime]
    (hQ₀ : Q₀.IsHomogeneous (homogeneousSubmodule (Fin N) K)) (hdim₀ : quotDim Q₀ = n + 2)
    {G : MvPolynomial (Fin N) K} {e : ℕ} (hG : G.IsHomogeneous e) (hGQ : G ∉ Q₀)
    (𝒬 : Finset (Ideal (MvPolynomial (Fin N) K)))
    (h𝒬 : ∀ Q ∈ 𝒬, Q.IsPrime ∧ Q.IsHomogeneous (homogeneousSubmodule (Fin N) K) ∧
      quotDim Q = n + 1 ∧ Q₀ ⊔ Ideal.span {G} ≤ Q)
    {p₀ : Polynomial ℚ} (hp₀ : ∀ᶠ t : ℕ in Filter.atTop, (homHilbert Q₀ t : ℚ) = p₀.eval (t : ℚ))
    (hd₀ : p₀.natDegree ≤ n + 1)
    {p : Ideal (MvPolynomial (Fin N) K) → Polynomial ℚ}
    (hp : ∀ Q ∈ 𝒬, ∀ᶠ t : ℕ in Filter.atTop, (homHilbert Q t : ℚ) = (p Q).eval (t : ℚ))
    (hd : ∀ Q ∈ 𝒬, (p Q).natDegree ≤ n) :
    ∑ Q ∈ 𝒬, (p Q).coeff n ≤ e * (n + 1) * p₀.coeff (n + 1) := by sorry
