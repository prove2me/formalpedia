-- Prove2me | Theorems.hex_80.hex_4b.Thm_GlobalTheory_GoodTop_integrableOn_poinVol
-- name    : GlobalTheory.GoodTop.integrableOn_poinVol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:33:37.511635+00:00
-- url     : https://prove2.me/theorems/804bd0e8-d29a-5eeb-96fe-0428fd1b7f5d
-- title:
--   Good Top: integrable On poin Vol
-- statement:
--   The Good Top construction uses the integrable On poin Vol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareVolumeIntegrableOnCompactPuncturedPolydi.lean#L11-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareVolumeIntegrableOnCompactPuncturedPolydi.lean#L11-L41

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_4e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPoincareAreaDensityPuncturedDiscStatement
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_a6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareVolumeIntegrableOnCompactPuncturedPolydi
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
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.integrableOn_poinVol {n : ℕ} (S : Finset (Fin n)) (K : Set (V n)) (hK : IsCompact K)
    (hS : ∀ v ∈ K, ∀ a ∈ S, ‖v a‖ ≤ 1 / 2) :
    IntegrableOn (fun v => ∏ a, (poinWt S v a)⁻¹ ^ 2) K := by sorry
