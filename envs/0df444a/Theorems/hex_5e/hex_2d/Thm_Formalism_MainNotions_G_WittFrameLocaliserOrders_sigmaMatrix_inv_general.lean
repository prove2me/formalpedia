-- Prove2me | Theorems.hex_5e.hex_2d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigmaMatrix_inv_general
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.sigmaMatrix_inv_general
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:12:44.079853+00:00
-- url     : https://prove2.me/theorems/5e2dea4d-0bca-43ba-a0ee-6ce007b1a286
-- title:
--   Witt Frame Localiser Orders: sigma Matrix inv general
-- statement:
--   The Witt Frame Localiser Orders construction uses the sigma Matrix inv general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1430-L1434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1430-L1434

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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.sigmaMatrix_inv_general {f : ℕ} [Algebra (WF p f) O] {k : ℕ} {g : Matrix (Fin k) (Fin k) (WF p f)}
    (hg : IsGLW g) (s : ℤ) : (sigMat p f O g s)⁻¹ = sigMat p f O g⁻¹ s := by sorry
