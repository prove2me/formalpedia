-- Prove2me | Theorems.hex_8e.hex_71.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_raw_symbol_order_other_planes
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.raw_symbol_order_other_planes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:57:17.055976+00:00
-- url     : https://prove2.me/theorems/8e71572c-4338-5d5b-a319-dd1c1c5961db
-- title:
--   Witt Frame Localiser Orders: raw symbol order other planes
-- statement:
--   The Witt Frame Localiser Orders construction uses the raw symbol order other planes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1566-L1588
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1566-L1588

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.raw_symbol_order_other_planes {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O]
    [Algebra (WF p n') O] (w : O) (Fr : Frames n' r) (hrk : r ≤ k) (Q : ℕ)
    {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (c' mu la : ℕ) (τ : Term n' k O)
    (hτ : τ.Valid p n' w n' r Q g) {g' : Matrix (Fin k) (Fin k) (WF p n')} (hg' : IsGLW g')
    (eR : InWj w (subst p n' O w n' r g' (Rloc p n' O Fr g)) 1) :
    InWj w (subst p n' O w n' r g' (τ.raw p n' w Fr hrk g c' mu la)) (τ.level + c') := by sorry
