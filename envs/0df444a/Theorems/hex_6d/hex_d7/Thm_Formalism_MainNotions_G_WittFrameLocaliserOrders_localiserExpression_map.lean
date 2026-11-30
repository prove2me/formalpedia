-- Prove2me | Theorems.hex_6d.hex_d7.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_localiserExpression_map
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.localiserExpression_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:00:03.539519+00:00
-- url     : https://prove2.me/theorems/6dd74267-0a8b-5a6d-8987-38954930ce07
-- title:
--   Witt Frame Localiser Orders: localiser Expression map
-- statement:
--   The Witt Frame Localiser Orders construction uses the localiser Expression map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L291-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L291-L294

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.localiserExpression_map {R R' : Type} [CommRing R] [CommRing R'] (Ψ : R →+* R') {r k : ℕ}
    (x : ℕ → Fin r → Fin k → R) (e : ℕ → Fin r → ℕ) (Q : ℕ → ℕ) (J : ℕ) :
    Ψ (localiserExpression x e Q J) = localiserExpression (fun j l b => Ψ (x j l b)) e Q J := by sorry
