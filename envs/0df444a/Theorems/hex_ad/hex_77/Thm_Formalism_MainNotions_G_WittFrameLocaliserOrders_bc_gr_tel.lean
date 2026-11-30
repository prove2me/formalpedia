-- Prove2me | Theorems.hex_ad.hex_77.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gr_tel
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_gr_tel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:54:36.552081+00:00
-- url     : https://prove2.me/theorems/ad77ace4-b4d0-55c2-b812-15737c4ad7ca
-- title:
--   Witt Frame Localiser Orders: bc gr tel
-- statement:
--   The Witt Frame Localiser Orders construction uses the bc gr tel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4100-L4118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4100-L4118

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_gr_tel (hmul : ∀ i j E E' a b, a ∈ G i E → b ∈ G j E' → a * b ∈ G (i + j) (E + E'))
    (hone : (1 : P) ∈ G 0 0) (hmono : ∀ i, G i 1 ⊆ G i 0) {κ : Type*} (s : Finset κ) (a b : κ → P) (e : κ → ι)
    (ha : ∀ t ∈ s, a t ∈ AddSubmonoid.closure (G (e t) 0)) (hb : ∀ t ∈ s, b t ∈ AddSubmonoid.closure (G (e t) 1)) :
    ∏ t ∈ s, (a t + b t) - ∏ t ∈ s, a t ∈ AddSubmonoid.closure (G (∑ t ∈ s, e t) 1) := by sorry
