-- Prove2me | Theorems.hex_be.hex_73.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_rational_plane_finrank
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.rational_plane_finrank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:56:39.36893+00:00
-- url     : https://prove2.me/theorems/be7373fc-4d38-50c6-866e-15ce02a87b16
-- title:
--   Witt Frame Localiser Orders: rational plane finrank
-- statement:
--   The Witt Frame Localiser Orders construction uses the rational plane finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L703-L712
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L703-L712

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
variable {p f r k : ℕ} [Fact p.Prime]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.rational_plane_finrank (hrk : r ≤ k) {g : Matrix (Fin k) (Fin k) (WF p f)} (hg : IsGLW g) :
    Module.finrank (GaloisField p f) (ratPlane p f r g) = r := by sorry
