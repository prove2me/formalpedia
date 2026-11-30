-- Prove2me | Theorems.hex_7a.hex_43.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___phiIt_8f2eca86025c
-- name    : P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___phiIt_8f2eca86025c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:22.238294+00:00
-- url     : https://prove2.me/theorems/7a4381a4-3f9c-5312-86bf-894f0be7a5e3
-- title:
--   P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   phi It 8f2eca86025c: P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   phi It 8f2eca86025c
-- statement:
--   The P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   phi It 8f2eca86025c construction uses the P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   phi It 8f2eca86025c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L112-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L112-L119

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

theorem P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___phiIt_8f2eca86025c (i : ZMod n) (k : ℕ) (v : V) :
    L.γ (i + (k : ZMod n)) (L.phiIt i k v) = L.phiIt i k (L.γ i v) := by sorry

alias «Formalism».«ExponentWindows».«E».«IdempotentNormalFormsRhoFacts».«γ_phiIt» := P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___phiIt_8f2eca86025c
