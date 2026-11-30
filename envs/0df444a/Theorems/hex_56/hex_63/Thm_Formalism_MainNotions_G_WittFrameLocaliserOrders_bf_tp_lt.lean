-- Prove2me | Theorems.hex_56.hex_63.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_lt
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_tp_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:48:01.622985+00:00
-- url     : https://prove2.me/theorems/5663670c-9449-4d56-a619-c2afef296900
-- title:
--   Witt Frame Localiser Orders: bf tp lt
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf tp lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2322-L2327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2322-L2327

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
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_tp_lt {b : ℤ} (h : bf_MT TT r u b) {c c' : ℕ} (h1 : 1 ≤ c) (h2 : c' ≤ 6 * r + 1) (he : Even c)
    (he' : Even c') (hlt : c < c') : bf_tp TT u b c < bf_tp TT u b c' := by sorry
