-- Prove2me | Theorems.hex_b7.hex_ae.Thm_GlobalTheory_SupConstSize_massLev_size
-- name    : GlobalTheory.SupConstSize.massLev_size
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:21:29.671748+00:00
-- url     : https://prove2.me/theorems/b7ae8870-17f8-58d7-a573-4ec236b49582
-- title:
--   Sup Const Size: mass Lev size
-- statement:
--   The Sup Const Size construction uses the mass Lev size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupremumConstantLogBound.lean#L33-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupremumConstantLogBound.lean#L33-L82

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

theorem GlobalTheory.SupConstSize.massLev_size (E : Type) [Field E] [NumberField E] [IsCMField E] (r M : ℕ) (L : ℝ)
    (hr : 2 ≤ r) (hM : 1 ≤ M) (hL : 1 ≤ L) (hfr : Real.log (fdeg E * r) ≤ L)
    (hlM : Real.log M ≤ 30 * L) (hdE : Real.log (dE E) ≤ 4 * fdeg E * L) :
    1 ≤ massLev E r M ∧ Real.log (massLev E r M) ≤ 80 * (fdeg E : ℝ) * (r : ℝ) ^ 2 * L := by sorry
