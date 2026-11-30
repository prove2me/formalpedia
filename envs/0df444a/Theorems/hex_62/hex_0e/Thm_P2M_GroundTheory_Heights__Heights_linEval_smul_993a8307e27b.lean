-- Prove2me | Theorems.hex_62.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_linEval_smul_993a8307e27b
-- name    : P2M_GroundTheory_Heights__Heights_linEval_smul_993a8307e27b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:18.773655+00:00
-- url     : https://prove2.me/theorems/620ecf2c-f823-5e8a-9fb3-b37ee4cf87ba
-- title:
--   P2 M Ground Theory Heights  Heights lin Eval smul 993a8307e27b: P2 M Ground Theory Heights  Heights lin Eval smul 993a8307e27b
-- statement:
--   The P2 M Ground Theory Heights  Heights lin Eval smul 993a8307e27b construction uses the P2 M Ground Theory Heights  Heights lin Eval smul 993a8307e27b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PFormIntSlice.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PFormIntSlice.lean#L19-L21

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

theorem P2M_GroundTheory_Heights__Heights_linEval_smul_993a8307e27b (ℓ x : Fin n → ℂ) (t : ℂ) : linEval ℓ (t • x) = t * linEval ℓ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«linEval_smul» := P2M_GroundTheory_Heights__Heights_linEval_smul_993a8307e27b
