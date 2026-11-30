-- Prove2me | Theorems.hex_72.hex_75.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_column_swap_injective
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.column_swap_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:35:08.08981+00:00
-- url     : https://prove2.me/theorems/72757673-ca8e-5c1d-bc80-29796b8ce3fd
-- title:
--   Witt Frame Localiser Orders: column swap injective
-- statement:
--   The Witt Frame Localiser Orders construction uses the column swap injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L331-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L331-L348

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.column_swap_injective {r k : ℕ} (hrk : r ≤ k) (i : Fin r) (c : Fin k) (hc : r ≤ c.val) :
    Function.Injective (Formalism.CountingSumsFrames.swapCol r k hrk i c) := by sorry
