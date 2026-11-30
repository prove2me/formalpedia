-- Prove2me | Theorems.hex_d7.hex_da.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_dualBasis_at_0be4444c405d
-- name    : P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_dualBasis_at_0be4444c405d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:18:31.269021+00:00
-- url     : https://prove2.me/theorems/d7daa0d0-d4d3-54f8-b7c5-fc2fa623ee6b
-- title:
--   P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf dual Basis at 0be4444c405d: P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf dual Basis at 0be4444c405d
-- statement:
--   The P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf dual Basis at 0be4444c405d construction uses the P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf dual Basis at 0be4444c405d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/LinearFormEqZeroOfIntegers.lean#L441-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/LinearFormEqZeroOfIntegers.lean#L441-L459

import Mathlib
import Definitions.hex_ff.hex_54.Def_GroundTheory_HeightsAndTheta_Theta_UnitaryReduction_UnipotentRadicalPlaces
import Definitions.hex_e7.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_LinearFormEqZeroOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.UnitaryReduction
open GroundTheory.Heights₂.Theta.UnitaryReduction.DualHomPf
open NumberField Module FunctionalEquationAlt FunctionalEquationAlt.MetSpace NumberField.InfinitePlace
open scoped InnerProductSpace nonZeroDivisors ComplexConjugate
variable {E : Type} [Field E] [NumberField E]
variable (S : MetSpace E) (τ : InfinitePlace E)

theorem P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_dualBasis_at_0be4444c405d (A : Submodule (𝓞 E) S.V) {n : ℕ} (a : Fin n → S.V) (σ : Fin n → (S.V →ₗ[E] E))
    (hid : ∀ x ∈ espan A, x = ∑ i, σ i x • a i) {x : S.FibSp τ}
    (hx : x ∈ S.fibSub (espan A) τ) :
    x = ∑ i, fibFun S τ (σ i) x • S.pt τ (a i) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«UnitaryReduction».«DualHomPf».«dualBasis_at» := P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_dualBasis_at_0be4444c405d
