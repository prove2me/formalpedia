-- Prove2me | Theorems.hex_a5.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ne_zero_of_mem_slice_132f34f577c8
-- name    : P2M_GroundTheory_Heights__Heights_ne_zero_of_mem_slice_132f34f577c8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:09.804533+00:00
-- url     : https://prove2.me/theorems/a593802d-b555-5d09-a86c-4e200d0e5ec6
-- title:
--   P2 M Ground Theory Heights  Heights ne zero of mem slice 132f34f577c8: P2 M Ground Theory Heights  Heights ne zero of mem slice 132f34f577c8
-- statement:
--   The P2 M Ground Theory Heights  Heights ne zero of mem slice 132f34f577c8 construction uses the P2 M Ground Theory Heights  Heights ne zero of mem slice 132f34f577c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PFormIntSlice.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PFormIntSlice.lean#L41-L45

import Mathlib
import Definitions.hex_8d.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StFormIntSlice
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_4f.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarIntChartChange
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_75.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFsLogSmul
import Definitions.hex_b4.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PPointLine
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_b5.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
open scoped ContDiff
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ne_zero_of_mem_slice_132f34f577c8 {W : Ideal (MvPolynomial (Fin n) ℂ)} {ℓ x : Fin n → ℂ}
    (hx : x ∈ zeroSet (W ⊔ Ideal.span {linForm ℓ - 1})) : x ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ne_zero_of_mem_slice» := P2M_GroundTheory_Heights__Heights_ne_zero_of_mem_slice_132f34f577c8
