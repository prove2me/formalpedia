-- Prove2me | Theorems.hex_4d.hex_35.Thm_GlobalTheory_GoodTop_det_dbar_eq_zero_of_row
-- name    : GlobalTheory.GoodTop.det_dbar_eq_zero_of_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:46:56.806014+00:00
-- url     : https://prove2.me/theorems/4d35fcbc-4a9d-5654-98a9-0ddb4cdb5404
-- title:
--   Good Top: det dbar eq zero of row
-- statement:
--   The Good Top construction uses the det dbar eq zero of row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAntiholomorphicJacobianEqZeroPoincareGro.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAntiholomorphicJacobianEqZeroPoincareGro.lean#L34-L39

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_da.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogCutoffCoordinateHyperplanesPoincareBounStatement
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDetLeOfWeightedEntryBoundStatement
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnOffCoordinateHyperplanesOfPoincareBoStatement
import Definitions.hex_70.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarJacobianDetEqZeroOfCompactSupportStatement
import Definitions.hex_40.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenOffCoordinateHyperplanesStatement
import Definitions.hex_49.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareVolumeIntegrableOnCompactPuncturedPolydiStatement
import Definitions.hex_de.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareCoordinateLengthMemIccAndPosStatement
import Definitions.hex_1b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAntiholomorphicJacobianEqZeroPoincareGro
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.det_dbar_eq_zero_of_row {n : ℕ} {g : Fin n → V n → ℂ} {v : V n} (j : Fin n)
    (h : g j =ᶠ[𝓝 v] fun _ => 0) :
    (Matrix.of fun i b => dbar (g i) v (coordVec b)).det = 0 := by sorry
