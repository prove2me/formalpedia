-- Prove2me | Theorems.hex_83.hex_59.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_fr_lt
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_fr_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:54:44.556029+00:00
-- url     : https://prove2.me/theorems/8359aab7-71d0-5f9d-ab7a-d9db38a415ee
-- title:
--   Witt Frame Localiser Orders: bd fr lt
-- statement:
--   The Witt Frame Localiser Orders construction uses the bd fr lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2189-L2192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2189-L2192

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_fr_lt {n' r : ℕ} (F : Frames n' r) (hs : ∀ j : ℤ, ∀ i, i + 1 < r → F.fr j i < F.fr j (i + 1)) (j : ℤ)
    {i k : ℕ} (hik : i < k) (hk : k < r) : F.fr j i < F.fr j k := by sorry
