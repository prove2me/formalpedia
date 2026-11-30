-- Prove2me | Theorems.hex_4d.hex_6b.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_mem_espan_of_smulIdeal_163fc46a0350
-- name    : P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_mem_espan_of_smulIdeal_163fc46a0350
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T10:05:44.048209+00:00
-- url     : https://prove2.me/theorems/4d6b3ddb-10c2-5046-b076-cd9a9533c624
-- title:
--   P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf mem espan of smul Ideal 163fc46a0350: P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf mem espan of smul Ideal 163fc46a03
-- statement:
--   The P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf mem espan of smul Ideal 163fc46a0350 construction uses the P2 M Ground Theory Heights  Theta Unitary Reduction Dual Hom Pf mem espan of smul Ideal 163fc46a0350 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/LinearFormEqZeroOfIntegers.lean#L534-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/LinearFormEqZeroOfIntegers.lean#L534-L543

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
variable {V V' : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
  [AddCommGroup V'] [Module E V'] [Module (𝓞 E) V'] [IsScalarTower (𝓞 E) E V']

theorem P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_mem_espan_of_smulIdeal_163fc46a0350 (aa : FractionalIdeal (𝓞 E)⁰ E) (A : Submodule (𝓞 E) V) {x : V}
    (hx : x ∈ smulIdeal aa A) : x ∈ espan A := by sorry

alias «GroundTheory».«Heights₂».«Theta».«UnitaryReduction».«DualHomPf».«mem_espan_of_smulIdeal» := P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_mem_espan_of_smulIdeal_163fc46a0350
