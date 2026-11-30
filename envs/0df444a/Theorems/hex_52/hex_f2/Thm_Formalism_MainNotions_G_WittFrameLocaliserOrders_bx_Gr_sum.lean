-- Prove2me | Theorems.hex_52.hex_f2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_sum
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:54:59.000124+00:00
-- url     : https://prove2.me/theorems/52f2ef30-4723-5b2d-8fc8-772aa51be041
-- title:
--   Witt Frame Localiser Orders: bx Gr sum
-- statement:
--   The Witt Frame Localiser Orders construction uses the bx Gr sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3963-L3969
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3963-L3969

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
variable {O : Type} [CommRing O] [IsDomain O] {n' k : ℕ}
variable {w : O} {r : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (TV n' k) (KK O))
    (h : ∀ i ∈ s, bx_Gr w r (P i)) : bx_Gr w r (∑ i ∈ s, P i) := by sorry
