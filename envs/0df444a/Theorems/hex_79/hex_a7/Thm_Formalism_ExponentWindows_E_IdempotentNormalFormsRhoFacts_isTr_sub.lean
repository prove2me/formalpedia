-- Prove2me | Theorems.hex_79.hex_a7.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_isTr_sub
-- name    : Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.isTr_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:35:21.019187+00:00
-- url     : https://prove2.me/theorems/79a783d3-bfaf-42d4-8247-1c210f2dd40b
-- title:
--   Idempotent Normal Forms Rho Facts: is Tr sub
-- statement:
--   The Idempotent Normal Forms Rho Facts construction uses the is Tr sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L212-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L212-L234

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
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
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
variable {L}

theorem Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.isTr_sub {c : ZMod n} {j M g sig : ℕ} {z₁ z₂ τ₁ τ₂ : V}
    (h₁ : L.IsTr c j M g sig z₁ τ₁) (h₂ : L.IsTr c j M g sig z₂ τ₂) :
    L.IsTr c j M g sig (z₁ - z₂) (τ₁ - τ₂) := by sorry
