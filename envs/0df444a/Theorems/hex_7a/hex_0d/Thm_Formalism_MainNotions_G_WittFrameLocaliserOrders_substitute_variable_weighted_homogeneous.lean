-- Prove2me | Theorems.hex_7a.hex_0d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_substitute_variable_weighted_homogeneous
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.substitute_variable_weighted_homogeneous
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:56:41.445531+00:00
-- url     : https://prove2.me/theorems/7a0d4e30-ad2b-5006-8e24-cdbd2be5d891
-- title:
--   Witt Frame Localiser Orders: substitute variable weighted homogeneous
-- statement:
--   The Witt Frame Localiser Orders construction uses the substitute variable weighted homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1361-L1372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1361-L1372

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
variable {n' k : ℕ}
variable {O : Type} [CommRing O] [IsDomain O]
variable {p : ℕ} [Fact p.Prime] [NeZero n'] [Algebra (WF p n') O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.substitute_variable_weighted_homogeneous (w : O) (r : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n')) (v : TV n' k) :
    IsWeightedHomogeneous (coordinatePositionWeight n' k) (subst p n' O w n' r g (X v)) (coordinatePositionWeight n' k v) := by sorry
