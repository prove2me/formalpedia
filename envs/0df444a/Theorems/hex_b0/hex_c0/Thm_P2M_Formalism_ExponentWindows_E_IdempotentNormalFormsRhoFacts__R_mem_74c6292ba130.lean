-- Prove2me | Theorems.hex_b0.hex_c0.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts__R_mem_74c6292ba130
-- name    : P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts__R_mem_74c6292ba130
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:33:06.967925+00:00
-- url     : https://prove2.me/theorems/b0c0e47f-2b58-4faa-b253-22d870aba20e
-- title:
--   P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts  R mem 74c6292ba130: P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts  R mem 74c6292ba130
-- statement:
--   The P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts  R mem 74c6292ba130 construction uses the P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts  R mem 74c6292ba130 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L279-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L279-L311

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

theorem P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts__R_mem_74c6292ba130 {c : ZMod n} {j M g sig : ℕ} {w τ : V} (hB : B.Good j M g)
    (h1 : ∀ i, ∀ v ∈ L.N i, L.γ i v - v ∈ sm X (L.N i))
    (h7 : ∀ (K : ℕ), ∀ v ∈ L.pull c j, B.lc ^ K • v ∈ sm (B.ff j M g) (L.pull c j) →
      v ∈ sm (B.ff j M g) (L.pull c j))
    (hw : L.Ic c w) (h : L.IsTr c j M g sig (L.γ c w - w) τ) :
    L.γ (c + (j : ZMod n)) (B.lc ^ sig • L.phiIt c j w - τ) - (B.lc ^ sig • L.phiIt c j w - τ)
      ∈ sm (B.ff j M g) (L.pull c j) := by sorry

alias «Formalism».«ExponentWindows».«E».«IdempotentNormalFormsRhoFacts».«γR_mem» := P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts__R_mem_74c6292ba130
