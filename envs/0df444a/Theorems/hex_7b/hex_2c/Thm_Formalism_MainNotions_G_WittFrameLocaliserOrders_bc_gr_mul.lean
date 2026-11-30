-- Prove2me | Theorems.hex_7b.hex_2c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gr_mul
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_gr_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:34:58.839452+00:00
-- url     : https://prove2.me/theorems/7b2c6d1c-4d05-483a-b7b0-e19875f89c90
-- title:
--   Witt Frame Localiser Orders: bc gr mul
-- statement:
--   The Witt Frame Localiser Orders construction uses the bc gr mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4080-L4087
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4080-L4087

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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {P : Type*} [CommRing P] {ι : Type*} [AddCommMonoid ι] {G : ι → ℕ → Set P}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_gr_mul (hmul : ∀ i j E E' a b, a ∈ G i E → b ∈ G j E' → a * b ∈ G (i + j) (E + E')) {i j : ι}
    {E E' : ℕ} {a b : P} (ha : a ∈ AddSubmonoid.closure (G i E)) (hb : b ∈ AddSubmonoid.closure (G j E')) :
    a * b ∈ AddSubmonoid.closure (G (i + j) (E + E')) := by sorry
