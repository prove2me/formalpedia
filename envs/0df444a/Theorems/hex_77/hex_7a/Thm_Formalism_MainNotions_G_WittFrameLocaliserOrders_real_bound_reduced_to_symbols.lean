-- Prove2me | Theorems.hex_77.hex_7a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_real_bound_reduced_to_symbols
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.real_bound_reduced_to_symbols
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:55:50.025745+00:00
-- url     : https://prove2.me/theorems/777a1a8e-efba-5b72-8eac-b48b5da94559
-- title:
--   Witt Frame Localiser Orders: real bound reduced to symbols
-- statement:
--   The Witt Frame Localiser Orders construction uses the real bound reduced to symbols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5813-L5814
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5813-L5814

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.real_bound_reduced_to_symbols (D : Formalism.BasicNotions.D7) (CLa CD Csz : ℝ) (hS : SymbolRealisabilityRemaining D CLa CD Csz) : Conclusion6 D CLa CD Csz := by sorry
