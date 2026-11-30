-- Prove2me | Theorems.hex_80.hex_08.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_pt_sum_smul__cca5697fea3e
-- name    : P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_pt_sum_smul__cca5697fea3e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:09:26.176944+00:00
-- url     : https://prove2.me/theorems/8008ef5f-b253-4799-b637-96867a917d51
-- title:
--   P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf pt sum smul  cca5697fea3e: P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf pt sum smul  cca5697fea3e
-- statement:
--   The P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf pt sum smul  cca5697fea3e construction uses the P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf pt sum smul  cca5697fea3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/LinearFormEqZeroOfIntegers.lean#L356-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/LinearFormEqZeroOfIntegers.lean#L356-L360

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

theorem P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_pt_sum_smul__cca5697fea3e {ι : Type} (s : Finset ι) (c : ι → E) (v : ι → S.V) :
    S.pt τ (∑ i ∈ s, c i • v i) = ∑ i ∈ s, τ.embedding (c i) • S.pt τ (v i) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«UnitaryReduction».«DualHomPf».«pt_sum_smul'» := P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_pt_sum_smul__cca5697fea3e
