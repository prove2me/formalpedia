-- Prove2me | Theorems.hex_5b.hex_74.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigMat_det_isUnit
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.sigMat_det_isUnit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:43:16.180211+00:00
-- url     : https://prove2.me/theorems/5b747533-812d-5b66-ac0d-bfd1fea98489
-- title:
--   Witt Frame Localiser Orders: sig Mat det is Unit
-- statement:
--   The Witt Frame Localiser Orders construction uses the sig Mat det is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L154-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L154-L157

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
variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.sigMat_det_isUnit {f : ℕ} [Algebra (WF p f) O] {k : ℕ} {g : Matrix (Fin k) (Fin k) (WF p f)}
    (hg : IsGLW g) (s : ℤ) : IsUnit (sigMat p f O g s).det := by sorry
