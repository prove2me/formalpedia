-- Prove2me | Theorems.hex_82.hex_22.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_one_le_first_length
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.one_le_first_length
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:00:10.658947+00:00
-- url     : https://prove2.me/theorems/82228ac6-d3bc-514a-ab50-1ade417c19df
-- title:
--   Witt Frame Localiser Orders: one le first length
-- statement:
--   The Witt Frame Localiser Orders construction uses the one le first length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5328-L5343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5328-L5343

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.one_le_first_length (p k N L₁ : ℕ) (Y : ℝ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (g7 : 256 * (k : ℝ) ^ 2 * N * Y ^ 2 ≤ (p : ℝ) ^ ((L₁ : ℤ) - 1)) : 1 ≤ L₁ := by sorry
