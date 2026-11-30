-- Prove2me | Theorems.hex_69.hex_93.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_multideg_unique
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.multideg_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:37:16.537791+00:00
-- url     : https://prove2.me/theorems/69935674-3525-57bd-a327-22340aad8971
-- title:
--   Witt Frame Localiser Orders: multideg unique
-- statement:
--   The Witt Frame Localiser Orders construction uses the multideg unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5735-L5741
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5735-L5741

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.multideg_unique {R : Type*} [CommRing R] {n' k : ℕ} {P : MvPolynomial (TV n' k) R} (hP : P ≠ 0)
    {d d' : Fin n' → ℕ} (h : HasMultideg P d) (h' : HasMultideg P d') : d' = d := by sorry
