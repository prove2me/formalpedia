-- Prove2me | Theorems.hex_86.hex_44.Thm_P2M_Formalism_ExponentWindows_E_GoodPlacesAlt___it_3aa1791f5cf6
-- name    : P2M_Formalism_ExponentWindows_E_GoodPlacesAlt___it_3aa1791f5cf6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:57:20.655055+00:00
-- url     : https://prove2.me/theorems/86446005-df63-42ab-a129-734295db5106
-- title:
--   P2 M Formalism Exponent Windows E Good Places Alt   it 3aa1791f5cf6: P2 M Formalism Exponent Windows E Good Places Alt   it 3aa1791f5cf6
-- statement:
--   The P2 M Formalism Exponent Windows E Good Places Alt   it 3aa1791f5cf6 construction uses the P2 M Formalism Exponent Windows E Good Places Alt   it 3aa1791f5cf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L46-L50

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

theorem P2M_Formalism_ExponentWindows_E_GoodPlacesAlt___it_3aa1791f5cf6 (B : Base O) (k : ℕ) (a : PowerSeries O) :
    B.γ ((⇑B.φ)^[k] a) = (⇑B.φ)^[k] (B.γ a) := by sorry

alias «Formalism».«ExponentWindows».«E».«GoodPlacesAlt».«γ_it» := P2M_Formalism_ExponentWindows_E_GoodPlacesAlt___it_3aa1791f5cf6
