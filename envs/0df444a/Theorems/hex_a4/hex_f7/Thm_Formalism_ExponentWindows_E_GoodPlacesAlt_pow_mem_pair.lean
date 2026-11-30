-- Prove2me | Theorems.hex_a4.hex_f7.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_pow_mem_pair
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.pow_mem_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:35:40.792812+00:00
-- url     : https://prove2.me/theorems/a4f7766c-0564-4195-af4f-17c4a61c15bd
-- title:
--   Good Places Alt: pow mem pair
-- statement:
--   The Good Places Alt construction uses the pow mem pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L69-L76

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

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.pow_mem_pair {a t y : PowerSeries O} (h : y ∈ Ideal.span {a, t}) (N : ℕ) :
    y ^ N ∈ Ideal.span {a, t ^ N} := by sorry
