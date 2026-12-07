-- Prove2me | Theorems.hex_c3.hex_8f.Thm_GlobalTheory_GoodTop_integrableOn_offHyp_of_norm_le_poin
-- name    : GlobalTheory.GoodTop.integrableOn_offHyp_of_norm_le_poin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:31:12.877184+00:00
-- url     : https://prove2.me/theorems/c38f35c9-bcfc-5eba-8388-20d745de651b
-- title:
--   Good Top: integrable On off Hyp of norm le poin
-- statement:
--   The Good Top construction uses the integrable On off Hyp of norm le poin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnOffCoordinateHyperplanesOfPoincareBo.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnOffCoordinateHyperplanesOfPoincareBo.lean#L12-L27

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_47.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenOffCoordinateHyperplanes
import Definitions.hex_49.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareVolumeIntegrableOnCompactPuncturedPolydiStatement
import Definitions.hex_df.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnOffCoordinateHyperplanesOfPoincareBo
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

theorem GlobalTheory.GoodTop.integrableOn_offHyp_of_norm_le_poin {n : ℕ} (S : Finset (Fin n)) (U K : Set (V n)) (g : V n → ℂ) (C : ℝ)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hs : ∀ v ∈ U, ∀ a ∈ S, ‖v a‖ ≤ 1 / 2)
    (hg : ContinuousOn g (offHyp S U)) (h0 : ∀ v ∈ offHyp S U, v ∉ K → g v = 0)
    (hb : ∀ v ∈ offHyp S U, v ∈ K → ‖g v‖ ≤ C * ∏ a, (poinWt S v a)⁻¹ ^ 2) :
    IntegrableOn g (offHyp S U) := by sorry
