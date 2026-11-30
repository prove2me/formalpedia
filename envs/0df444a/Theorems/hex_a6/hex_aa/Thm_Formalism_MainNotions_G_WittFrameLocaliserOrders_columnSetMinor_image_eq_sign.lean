-- Prove2me | Theorems.hex_a6.hex_aa.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_columnSetMinor_image_eq_sign
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.columnSetMinor_image_eq_sign
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:55:04.452109+00:00
-- url     : https://prove2.me/theorems/a6aadaac-6873-54ec-9468-6b638b7e840a
-- title:
--   Witt Frame Localiser Orders: column Set Minor image eq sign
-- statement:
--   The Witt Frame Localiser Orders construction uses the column Set Minor image eq sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L296-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L296-L320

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.columnSetMinor_image_eq_sign {r k : ℕ} (c : Fin r → Fin k) (hc : Function.Injective c) :
    ∃ σ : Equiv.Perm (Fin r), ∀ (R : Type) [CommRing R] (x : Fin r → Fin k → R) (e : Fin r → ℕ),
      columnSetMinor x e (univ.image c) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * entrywisePowerMinor x e c := by sorry
