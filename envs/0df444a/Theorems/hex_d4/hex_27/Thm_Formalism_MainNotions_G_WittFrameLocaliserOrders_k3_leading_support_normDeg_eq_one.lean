-- Prove2me | Theorems.hex_d4.hex_27.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_k3_leading_support_normDeg_eq_one
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.k3_leading_support_normDeg_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:55:40.941943+00:00
-- url     : https://prove2.me/theorems/d4270e6b-e4dd-5957-89db-ce913fc93dfb
-- title:
--   Witt Frame Localiser Orders: k3 leading support norm Deg eq one
-- statement:
--   The Witt Frame Localiser Orders construction uses the k3 leading support norm Deg eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3437-L3447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3437-L3447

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.k3_leading_support_normDeg_eq_one (w : O) (Fr : Frames n' r) (hrk : r ≤ k) (hn : Even n') (s : ℤ) (hs : ¬ Even s)
    (hA : RowsEvenTopsBefore Fr s) (l : Fin r) :
    ∀ m ∈ (pairingKeyLeadingPart p w Fr hrk s l).support, normDeg r m = 1 := by sorry
