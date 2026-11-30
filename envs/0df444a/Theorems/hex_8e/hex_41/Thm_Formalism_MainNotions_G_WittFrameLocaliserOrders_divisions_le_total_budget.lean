-- Prove2me | Theorems.hex_8e.hex_41.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_divisions_le_total_budget
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.divisions_le_total_budget
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:55:29.294856+00:00
-- url     : https://prove2.me/theorems/8e4190aa-8937-57d0-ad88-9cfc6deebc93
-- title:
--   Witt Frame Localiser Orders: divisions le total budget
-- statement:
--   The Witt Frame Localiser Orders construction uses the divisions le total budget property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5121-L5124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5121-L5124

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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.divisions_le_total_budget {n' r : ℕ} [NeZero n'] (p : ℕ) (Fr : Frames n' r) (k N₁ Q c' ntops : ℕ)
    (h : ntops ≤ N₁) :
    ntops * ((2 * Q + 3) * c' + k * Q + c') + (c' * alphaMax p Fr k + 2 * c') ≤ mStar p Fr k N₁ Q c' := by sorry
