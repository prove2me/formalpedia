-- Prove2me | Theorems.hex_62.hex_09.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_rational_plane_eq_span
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.rational_plane_eq_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:41:23.115976+00:00
-- url     : https://prove2.me/theorems/6209ed55-0988-4824-a5f7-9d7725dd8d66
-- title:
--   Witt Frame Localiser Orders: rational plane eq span
-- statement:
--   The Witt Frame Localiser Orders construction uses the rational plane eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L691-L701
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L691-L701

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.rational_plane_eq_span (hrk : r ≤ k) (g : Matrix (Fin k) (Fin k) (WF p f)) :
    ratPlane p f r g = Submodule.span (GaloisField p f)
      (Set.range fun i : Fin r => fun c => WittVector.constantCoeff (g⁻¹ (Fin.castLE hrk i) c)) := by sorry
