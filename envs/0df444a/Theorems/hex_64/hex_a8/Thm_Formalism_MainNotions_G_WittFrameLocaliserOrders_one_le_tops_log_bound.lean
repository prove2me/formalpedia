-- Prove2me | Theorems.hex_64.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_one_le_tops_log_bound
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.one_le_tops_log_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:00:10.385263+00:00
-- url     : https://prove2.me/theorems/64a8fab1-bd10-53d6-8a4d-34cfbd27e61f
-- title:
--   Witt Frame Localiser Orders: one le tops log bound
-- statement:
--   The Witt Frame Localiser Orders construction uses the one le tops log bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5386-L5424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5386-L5424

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.one_le_tops_log_bound (C : ℝ) (hC : 1 ≤ C) (p r N k n' G' a c0 c'' cStar : ℕ) (Y Dd : ℝ) (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hN : 1 ≤ N) (hk : 1 ≤ k) (hG : 1 ≤ G') (hY : 1 ≤ Y)
    (g8 : (C + 1) * (N : ℝ) * (k : ℝ) ^ 2 * Real.logb p a ≤ Dd) (g9 : 8 * (Dd + 1) ≤ (cStar : ℝ))
    (g10 : C * (k : ℝ) ^ 3 * (r : ℝ) ^ 2 * N * ((p : ℝ) ^ G') ^ 5 *
      ((cStar : ℝ) + ((r : ℝ) * N * c0 + 2 * r * n' * c'')) * Y ≤ a) :
    1 ≤ (N : ℝ) * (k : ℝ) ^ 2 * Real.logb p a := by sorry
