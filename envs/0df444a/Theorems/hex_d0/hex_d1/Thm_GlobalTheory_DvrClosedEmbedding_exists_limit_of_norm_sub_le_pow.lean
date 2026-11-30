-- Prove2me | Theorems.hex_d0.hex_d1.Thm_GlobalTheory_DvrClosedEmbedding_exists_limit_of_norm_sub_le_pow
-- name    : GlobalTheory.DvrClosedEmbedding.exists_limit_of_norm_sub_le_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:02:52.302555+00:00
-- url     : https://prove2.me/theorems/d0d1b81e-111e-5489-a02e-ae9750a4522b
-- title:
--   Dvr Closed Embedding: exists limit of norm sub le pow
-- statement:
--   The Dvr Closed Embedding construction uses the exists limit of norm sub le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsCompleteIsAlgClosedAddValuation.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsCompleteIsAlgClosedAddValuation.lean#L52-L68

import Mathlib
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFinSiteSiteAlg
import Definitions.hex_7f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsCompleteIsAlgClosedAddValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj NumberField
open GlobalTheory GlobalTheory.DvrClosedEmbedding

theorem GlobalTheory.DvrClosedEmbedding.exists_limit_of_norm_sub_le_pow {C : Type} [NormedField C] [IsUltrametricDist C]
    [CompleteSpace C] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (s : ℕ → C)
    (hs : ∀ n, ‖s (n + 1) - s n‖ ≤ r ^ n) : ∃ x, ∀ n, ‖x - s n‖ ≤ r ^ n := by sorry
