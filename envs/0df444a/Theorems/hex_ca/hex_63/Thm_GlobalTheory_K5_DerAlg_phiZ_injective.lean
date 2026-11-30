-- Prove2me | Theorems.hex_ca.hex_63.Thm_GlobalTheory_K5_DerAlg_phiZ_injective
-- name    : GlobalTheory.K5.DerAlg.phiZ_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:44:38.475979+00:00
-- url     : https://prove2.me/theorems/ca63bee5-7b58-5e36-a12e-6296c567ef55
-- title:
--   Der Alg: phi Z injective
-- statement:
--   The Der Alg construction uses the phi Z injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationEqZeroOfIsAlgebraicOverPadicIntegers.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationEqZeroOfIsAlgebraicOverPadicIntegers.lean#L16-L25

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationEqZeroOfIsAlgebraicOverPadicIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.DerAlg
open Polynomial
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.DerAlg.phiZ_injective [CharZero Ω] : Function.Injective (phiZ p Ω) := by sorry
