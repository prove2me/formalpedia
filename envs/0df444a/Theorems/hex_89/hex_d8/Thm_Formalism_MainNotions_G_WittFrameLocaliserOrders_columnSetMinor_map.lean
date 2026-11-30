-- Prove2me | Theorems.hex_89.hex_d8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_columnSetMinor_map
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.columnSetMinor_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:55:08.181467+00:00
-- url     : https://prove2.me/theorems/89d815f3-5657-5fb7-a93f-af31d7e9668a
-- title:
--   Witt Frame Localiser Orders: column Set Minor map
-- statement:
--   The Witt Frame Localiser Orders construction uses the column Set Minor map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L283-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L283-L289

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.columnSetMinor_map {R R' : Type} [CommRing R] [CommRing R'] (Ψ : R →+* R') {r k : ℕ} (x : Fin r → Fin k → R)
    (e : Fin r → ℕ) (I : Finset (Fin k)) :
    Ψ (columnSetMinor x e I) = columnSetMinor (fun l b => Ψ (x l b)) e I := by sorry
