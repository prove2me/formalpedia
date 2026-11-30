-- Prove2me | Theorems.hex_66.hex_e4.Thm_GlobalTheory_ArcSeries_mem_of_isIntegral
-- name    : GlobalTheory.ArcSeries.mem_of_isIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:31:53.57198+00:00
-- url     : https://prove2.me/theorems/66e46832-5b21-527d-9798-3558d37f7e08
-- title:
--   Arc Series: mem of is Integral
-- statement:
--   The Arc Series construction uses the mem of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSums.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSums.lean#L67-L71

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_68.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSeriesRingHomExtendingFiniteFreeStatement
import Definitions.hex_6e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRingHomPowerSeriesRootStatement
import Definitions.hex_2a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTxEvEqMapArcRootStatement
import Definitions.hex_11.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Ex
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ArcSeries

theorem GlobalTheory.ArcSeries.mem_of_isIntegral {R K : Type} [CommRing R] [Field K] [Algebra R K] (S : ValuationSubring K)
    (h : ∀ r, algebraMap R K r ∈ S) {x : K} (hx : IsIntegral R x) : x ∈ S := by sorry
