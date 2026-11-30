-- Prove2me | Theorems.hex_56.hex_80.Thm_GlobalTheory_HormanderBall_norm_sum_mul_conj_sq_le
-- name    : GlobalTheory.HormanderBall.norm_sum_mul_conj_sq_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:03:25.069301+00:00
-- url     : https://prove2.me/theorems/568063ee-4545-5d22-8705-51e4b268bc80
-- title:
--   Hormander Ball: norm sum mul conj sq le
-- statement:
--   The Hormander Ball construction uses the norm sum mul conj sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HormanderEstimateOnBallConstLeviBound.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HormanderEstimateOnBallConstLeviBound.lean#L20-L29

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallExistsEtaleSteinExhaustionStatement
import Definitions.hex_69.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HormanderEstimateOnBallConstLeviBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.HormanderBall
open ReciprocityTheory.ChartRestriction.G.AR.Up.HE

theorem GlobalTheory.HormanderBall.norm_sum_mul_conj_sq_le {n : ℕ} (a ξ : Fin n → ℂ) :
    ‖∑ j, a j * (starRingEnd ℂ) (ξ j)‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖ξ j‖ ^ 2 := by sorry
