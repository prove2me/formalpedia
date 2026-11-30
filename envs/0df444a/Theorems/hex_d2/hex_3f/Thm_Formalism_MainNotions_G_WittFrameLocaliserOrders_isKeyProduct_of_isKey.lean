-- Prove2me | Theorems.hex_d2.hex_3f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_isKeyProduct_of_isKey
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.isKeyProduct_of_isKey
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:54:05.258259+00:00
-- url     : https://prove2.me/theorems/d23fccf1-3efa-41f7-861f-93a389d40dfa
-- title:
--   Witt Frame Localiser Orders: is Key Product of is Key
-- statement:
--   The Witt Frame Localiser Orders construction uses the is Key Product of is Key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4134-L4136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4134-L4136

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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.isKeyProduct_of_isKey {ka ka0 : MvPolynomial (TV n' k) (KK O)} {o : ℕ} (h : IsKey p n' w n' r Q g ka o ka0)
    (h1 : OnTops Fr ka) (h2 : OnTops Fr ka0) : bc_KP w Fr Q g ka0 o := by sorry
