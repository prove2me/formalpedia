-- Prove2me | Theorems.hex_a0.hex_85.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___N_bafa48c0bb57
-- name    : P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___N_bafa48c0bb57
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:33:26.298594+00:00
-- url     : https://prove2.me/theorems/a085b64b-28da-4f73-b80f-b92b9139518e
-- title:
--   P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   N bafa48c0bb57: P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   N bafa48c0bb57
-- statement:
--   The P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   N bafa48c0bb57 construction uses the P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   N bafa48c0bb57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L131-L134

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

theorem P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___N_bafa48c0bb57 (h1 : ∀ i, ∀ v ∈ L.N i, L.γ i v - v ∈ sm X (L.N i)) {i : ZMod n} {v : V}
    (hv : v ∈ L.N i) : L.γ i v ∈ L.N i := by sorry

alias «Formalism».«ExponentWindows».«E».«IdempotentNormalFormsRhoFacts».«γ_N» := P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___N_bafa48c0bb57
