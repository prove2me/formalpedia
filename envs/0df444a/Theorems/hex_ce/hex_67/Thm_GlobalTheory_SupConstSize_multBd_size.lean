-- Prove2me | Theorems.hex_ce.hex_67.Thm_GlobalTheory_SupConstSize_multBd_size
-- name    : GlobalTheory.SupConstSize.multBd_size
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:04:18.353551+00:00
-- url     : https://prove2.me/theorems/ce67938e-ba99-5a02-a624-aa5cd6bfcbdf
-- title:
--   Sup Const Size: mult Bd size
-- statement:
--   The Sup Const Size construction uses the mult Bd size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupremumConstantLogBound.lean#L130-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupremumConstantLogBound.lean#L130-L176

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_b8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSizeBoundsClassNumberVolume
import Definitions.hex_b6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogClassNumberLeLogAbsDiscrDiv
import Definitions.hex_fe.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupremumConstantLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.SupConstSize
open Real
open NumberField MeasureTheory
open scoped ENNReal
open Real

theorem GlobalTheory.SupConstSize.multBd_size (E : Type) [Field E] [NumberField E] (r : ℕ)
    (ε B : ℝ) (hf : 1 ≤ (_root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E : ℝ)) (hr : 1 ≤ (r : ℝ)) (hε : 0 < ε) (hB : 1 ≤ B) (hεB : 1 / B ≤ ε) :
    1 ≤ _root_.GlobalTheory.LevGeo.multBd E r ε ∧
      Real.log (_root_.GlobalTheory.LevGeo.multBd E r ε) ≤ 2 * (_root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E : ℝ) * (r : ℝ) ^ 2 *
        (Real.log 16 + 2 * (Real.log (_root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E) + Real.log r) + Real.log (_root_.ReciprocityTheory.ChartRestriction.G.FD.dE E) + Real.log B) := by sorry
