-- Prove2me | Theorems.hex_75.hex_71.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_minor_leading_part_normal_degree
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.minor_leading_part_normal_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:55:41.838294+00:00
-- url     : https://prove2.me/theorems/757157a9-779d-5471-929e-9f3e7c122edb
-- title:
--   Witt Frame Localiser Orders: minor leading part normal degree
-- statement:
--   The Witt Frame Localiser Orders construction uses the minor leading part normal degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3423-L3435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3423-L3435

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.minor_leading_part_normal_degree (w : O) (Fr : Frames n' r) (hrk : r ≤ k) (hn : Even n') (s : ℤ) (hs : Even s)
    (hA : RowsEvenTopsBefore Fr s) (c : Fin k) (hc : r ≤ c.val) :
    ∀ m ∈ (firstKeyLeading p w Fr hrk s c).support, normDeg r m = 1 := by sorry
