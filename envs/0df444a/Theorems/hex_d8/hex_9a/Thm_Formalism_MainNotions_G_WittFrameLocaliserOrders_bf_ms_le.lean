-- Prove2me | Theorems.hex_d8.hex_9a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_ms_le
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_ms_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:30.1878+00:00
-- url     : https://prove2.me/theorems/d89aa14d-eba9-57a5-aee1-5382b8b14969
-- title:
--   Witt Frame Localiser Orders: bf ms le
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf ms le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2799-L2803
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2799-L2803

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable (T : Finset ℕ) (r u t : ℕ)
variable {T r u t}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_ms_le {a a' : ℕ} (h : a ≤ a') (h' : a' < (bf_MS T r u t).card) :
    bf_ms T r u t a ≤ bf_ms T r u t a' := by sorry
