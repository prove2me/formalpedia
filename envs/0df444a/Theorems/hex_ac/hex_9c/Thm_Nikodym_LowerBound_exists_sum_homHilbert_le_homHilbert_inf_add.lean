-- Prove2me | Theorems.hex_ac.hex_9c.Thm_Nikodym_LowerBound_exists_sum_homHilbert_le_homHilbert_inf_add
-- name    : Nikodym.LowerBound.exists_sum_homHilbert_le_homHilbert_inf_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:55:49.670568+00:00
-- url     : https://prove2.me/theorems/ac9c9147-6bc2-5c75-8713-19dd2c65225f
-- title:
--   Lower Bound: exists sum hom Hilbert le hom Hilbert inf add
-- statement:
--   Blueprint B02(iii): **sum over a finset of components.** For `K` infinite and a finset `𝒬` of
--   homogeneous primes of quotient dimension `m + 2`, there is `C` with
--   `∑_{Q ∈ 𝒬} homHilbert Q t ≤ homHilbert (⨅ 𝒬) t + C * (t + m).choose m` for all `t`. Induction on
--   `𝒬` with the inclusion–exclusion identity `homHilbert_inf_add_homHilbert_sup`: the correction
--   ideal `Q ⊔ ⨅ 𝒬'` has quotient dimension `≤ m + 1` (every prime over it contains `Q` and some
--   `Q' ∈ 𝒬'`, `Q' ≠ Q`), so its Hilbert function is `O((t + m).choose m)` by B02(ii).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L231-L264
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L231-L264

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}

theorem Nikodym.LowerBound.exists_sum_homHilbert_le_homHilbert_inf_add [Infinite K] {m : ℕ}
    (𝒬 : Finset (Ideal (MvPolynomial (Fin N) K)))
    (h𝒬 : ∀ Q ∈ 𝒬, Q.IsPrime ∧ Q.IsHomogeneous (homogeneousSubmodule (Fin N) K) ∧
      quotDim Q = m + 2) :
    ∃ C : ℕ, ∀ t, ∑ Q ∈ 𝒬, homHilbert Q t ≤ homHilbert (𝒬.inf id) t + C * (t + m).choose m := by sorry
