-- Prove2me | Theorems.hex_c7.hex_4b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_galois_field_frobenius_period
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.galois_field_frobenius_period
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:35:41.804416+00:00
-- url     : https://prove2.me/theorems/c74b1e0c-72ab-5610-8ce1-f355a65579ee
-- title:
--   Witt Frame Localiser Orders: galois field frobenius period
-- statement:
--   The Witt Frame Localiser Orders construction uses the galois field frobenius period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L435-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L435-L444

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.galois_field_frobenius_period {p f : ℕ} [Fact p.Prime] (hf : f ≠ 0) (y : GaloisField p f) (m t : ℕ) :
    y ^ p ^ (m + f * t) = y ^ p ^ m := by sorry
