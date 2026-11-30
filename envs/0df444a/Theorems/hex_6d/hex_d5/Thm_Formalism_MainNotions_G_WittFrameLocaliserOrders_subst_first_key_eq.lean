-- Prove2me | Theorems.hex_6d.hex_d5.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_first_key_eq
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.subst_first_key_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:57:24.67584+00:00
-- url     : https://prove2.me/theorems/6dd5a391-0673-5eee-9063-b75bc3a7bcca
-- title:
--   Witt Frame Localiser Orders: subst first key eq
-- statement:
--   The Witt Frame Localiser Orders construction uses the subst first key eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3227-L3241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3227-L3241

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.subst_first_key_eq (w : O) (Fr : Frames n' r) (hrk : r ≤ k) {g : Matrix (Fin k) (Fin k) (WF p n')}
    (hg : IsGLW g) (hn : Even n') (s : ℤ) (hs : Even s) (hA : RowsEvenTopsBefore Fr s) (c : Fin k) (hc : r ≤ c.val) :
    subst p n' O w n' r g (firstKeyMinor p O Fr hrk g s c) = MvPolynomial.map (algebraMap O (KK O))
      (Formalism.CountingSumsFrames.borderedMatrix r (fun i => X (posOf n' s, Fin.castLE hrk i)) (C w * X (posOf n' s, c)) (topPairingMatrix p O Fr hrk s)
        (fun l => (C w * X (posOf n' (Arow Fr s l.val), c)) ^ rowPowerExponent p Fr s l.val)).det := by sorry
