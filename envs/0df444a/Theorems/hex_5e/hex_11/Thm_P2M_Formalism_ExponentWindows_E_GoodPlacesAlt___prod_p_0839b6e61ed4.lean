-- Prove2me | Theorems.hex_5e.hex_11.Thm_P2M_Formalism_ExponentWindows_E_GoodPlacesAlt___prod_p_0839b6e61ed4
-- name    : P2M_Formalism_ExponentWindows_E_GoodPlacesAlt___prod_p_0839b6e61ed4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:57:09.715187+00:00
-- url     : https://prove2.me/theorems/5e116c76-b0f6-52f6-a485-c72c5abd1418
-- title:
--   P2 M Formalism Exponent Windows E Good Places Alt   prod p 0839b6e61ed4: P2 M Formalism Exponent Windows E Good Places Alt   prod p 0839b6e61ed4
-- statement:
--   The P2 M Formalism Exponent Windows E Good Places Alt   prod p 0839b6e61ed4 construction uses the P2 M Formalism Exponent Windows E Good Places Alt   prod p 0839b6e61ed4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L52-L55

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O]

theorem P2M_Formalism_ExponentWindows_E_GoodPlacesAlt___prod_p_0839b6e61ed4 (B : Base O) (k : ℕ) (e : ℕ → ℕ) :
    B.φ (∏ s ∈ Finset.range k, B.p s ^ e s) = ∏ s ∈ Finset.range k, B.p (s + 1) ^ e s := by sorry

alias «Formalism».«ExponentWindows».«E».«GoodPlacesAlt».«φ_prod_p» := P2M_Formalism_ExponentWindows_E_GoodPlacesAlt___prod_p_0839b6e61ed4
