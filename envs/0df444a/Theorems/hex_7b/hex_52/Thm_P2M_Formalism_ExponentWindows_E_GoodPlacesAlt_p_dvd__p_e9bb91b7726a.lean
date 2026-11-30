-- Prove2me | Theorems.hex_7b.hex_52.Thm_P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_p_dvd__p_e9bb91b7726a
-- name    : P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_p_dvd__p_e9bb91b7726a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:30.926782+00:00
-- url     : https://prove2.me/theorems/7b523eec-2011-56ea-8d73-f004af3a1028
-- title:
--   P2 M Formalism Exponent Windows E Good Places Alt p dvd  p e9bb91b7726a: P2 M Formalism Exponent Windows E Good Places Alt p dvd  p e9bb91b7726a
-- statement:
--   The P2 M Formalism Exponent Windows E Good Places Alt p dvd  p e9bb91b7726a construction uses the P2 M Formalism Exponent Windows E Good Places Alt p dvd  p e9bb91b7726a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L120-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L120-L123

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

theorem P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_p_dvd__p_e9bb91b7726a (B : Base O) (h : B.E4) (s : ℕ) : B.p s ∣ B.γ (B.p s) := by sorry

alias «Formalism».«ExponentWindows».«E».«GoodPlacesAlt».«p_dvd_γp» := P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_p_dvd__p_e9bb91b7726a
