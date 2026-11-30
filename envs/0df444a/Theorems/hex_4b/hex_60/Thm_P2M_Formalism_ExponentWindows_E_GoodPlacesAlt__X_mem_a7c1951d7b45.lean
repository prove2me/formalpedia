-- Prove2me | Theorems.hex_4b.hex_60.Thm_P2M_Formalism_ExponentWindows_E_GoodPlacesAlt__X_mem_a7c1951d7b45
-- name    : P2M_Formalism_ExponentWindows_E_GoodPlacesAlt__X_mem_a7c1951d7b45
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:28.141935+00:00
-- url     : https://prove2.me/theorems/4b609bd3-3ba6-54de-afdd-7d9fa14dd958
-- title:
--   P2 M Formalism Exponent Windows E Good Places Alt  X mem a7c1951d7b45: P2 M Formalism Exponent Windows E Good Places Alt  X mem a7c1951d7b45
-- statement:
--   The P2 M Formalism Exponent Windows E Good Places Alt  X mem a7c1951d7b45 construction uses the P2 M Formalism Exponent Windows E Good Places Alt  X mem a7c1951d7b45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L78-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L78-L88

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

theorem P2M_Formalism_ExponentWindows_E_GoodPlacesAlt__X_mem_a7c1951d7b45 (B : Base O) (hl : 1 ≤ B.ℓ) (h : B.E3) :
    B.φ X ∈ Ideal.span {B.lc, (X : PowerSeries O) ^ B.ℓ} := by sorry

alias «Formalism».«ExponentWindows».«E».«GoodPlacesAlt».«φX_mem» := P2M_Formalism_ExponentWindows_E_GoodPlacesAlt__X_mem_a7c1951d7b45
