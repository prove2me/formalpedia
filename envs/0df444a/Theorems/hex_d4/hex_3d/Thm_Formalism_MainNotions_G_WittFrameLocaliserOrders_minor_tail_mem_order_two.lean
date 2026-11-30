-- Prove2me | Theorems.hex_d4.hex_3d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_minor_tail_mem_order_two
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.minor_tail_mem_order_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:55:44.26183+00:00
-- url     : https://prove2.me/theorems/d43d3394-218f-5c82-9731-67c4f3663142
-- title:
--   Witt Frame Localiser Orders: minor tail mem order two
-- statement:
--   The Witt Frame Localiser Orders construction uses the minor tail mem order two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3314-L3334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3314-L3334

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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.minor_tail_mem_order_two (hp : 2 ≤ p) (w : O) (Fr : Frames n' r) (hrk : r ≤ k) {g : Matrix (Fin k) (Fin k) (WF p n')}
    (hg : IsGLW g) (hn : Even n') (s : ℤ) (hs : Even s) (hA : RowsEvenTopsBefore Fr s) (c : Fin k) (hc : r ≤ c.val) :
    InWj w (subst p n' O w n' r g (firstKeyMinor p O Fr hrk g s c) - firstKeyLeading p w Fr hrk s c) 2 := by sorry
