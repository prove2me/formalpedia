-- Prove2me | Theorems.hex_c0.hex_cf.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___sm_9f5f925662ef
-- name    : P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___sm_9f5f925662ef
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:33:11.466948+00:00
-- url     : https://prove2.me/theorems/c0cfb938-a386-4c20-a52a-593269fae686
-- title:
--   P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   sm 9f5f925662ef: P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   sm 9f5f925662ef
-- statement:
--   The P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   sm 9f5f925662ef construction uses the P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   sm 9f5f925662ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L160-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L160-L165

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

theorem P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___sm_9f5f925662ef {a : PowerSeries O} (ha : B.γ a ∈ Ideal.span {a}) {i : ZMod n}
    {S : Submodule (PowerSeries O) V} (hS : ∀ v ∈ S, L.γ i v ∈ S) {v : V} (hv : v ∈ sm a S) :
    L.γ i v ∈ sm a S := by sorry

alias «Formalism».«ExponentWindows».«E».«IdempotentNormalFormsRhoFacts».«γ_sm» := P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___sm_9f5f925662ef
