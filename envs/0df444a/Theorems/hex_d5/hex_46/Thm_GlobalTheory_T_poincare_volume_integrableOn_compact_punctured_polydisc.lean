-- Prove2me | Theorems.hex_d5.hex_46.Thm_GlobalTheory_T_poincare_volume_integrableOn_compact_punctured_polydisc
-- name    : GlobalTheory.T.poincare_volume_integrableOn_compact_punctured_polydisc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:29:07.901954+00:00
-- url     : https://prove2.me/theorems/d5466b7b-faef-5283-8528-561d6878174f
-- title:
--   T: poincare volume integrable On compact punctured polydisc
-- statement:
--   The T construction uses the poincare volume integrable On compact punctured polydisc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareVolumeIntegrableOnCompactPuncturedPolydiStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareVolumeIntegrableOnCompactPuncturedPolydiStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareVolumeIntegrableOnCompactPuncturedPolydi
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_49.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareVolumeIntegrableOnCompactPuncturedPolydiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.poincare_volume_integrableOn_compact_punctured_polydisc : ∀ {n : ℕ} (S : Finset (Fin n)) (K : Set (V n)), IsCompact K → (∀ v ∈ K, ∀ a ∈ S, ‖v a‖ ≤ 1 / 2) → IntegrableOn (fun v => ∏ a, (poinWt S v a)⁻¹ ^ 2) K := by sorry
