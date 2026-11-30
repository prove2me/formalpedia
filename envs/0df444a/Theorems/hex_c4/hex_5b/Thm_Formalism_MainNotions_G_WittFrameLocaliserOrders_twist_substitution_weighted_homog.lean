-- Prove2me | Theorems.hex_c4.hex_5b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_twist_substitution_weighted_homog
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.twist_substitution_weighted_homog
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:43:17.835229+00:00
-- url     : https://prove2.me/theorems/c45beb94-3d2b-5d08-898a-5cbf5d17b189
-- title:
--   Witt Frame Localiser Orders: twist substitution weighted homog
-- statement:
--   The Witt Frame Localiser Orders construction uses the twist substitution weighted homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4946-L4960
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4946-L4960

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.twist_substitution_weighted_homog {R : Type} [CommRing R] {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)
    (m : ι × Fin n →₀ ℕ) (c : R) :
    IsWeightedHomogeneous letterWeight (twistSub (R := R) LL S j (monomial m c)) (Finsupp.weight letterWeight m) := by sorry
