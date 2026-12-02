-- Prove2me | Theorems.hex_a8.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Lattice_exists_basis_span_eq_of_saturated
-- name    : GlobalTheory.CompanionTheory.Ar.Lattice.exists_basis_span_eq_of_saturated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:53:33.573566+00:00
-- url     : https://prove2.me/theorems/a8f19a9e-812c-4493-af1c-c645b94fd0b0
-- title:
--   Lattice: exists basis span eq of saturated
-- statement:
--   The Lattice construction uses the exists basis span eq of saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsBasisSubsetOfSaturatedSubmodule.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsBasisSubsetOfSaturatedSubmodule.lean#L6-L11

import Mathlib
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestTer
import Definitions.hex_08.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBasisSubsetOfSaturatedSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lattice

theorem GlobalTheory.CompanionTheory.Ar.Lattice.exists_basis_span_eq_of_saturated (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (N : Submodule ℤ Λ)
    (hN : ∀ (v : Λ) (n : ℤ), n ≠ 0 → n • v ∈ N → v ∈ N) :
    ∃ (k n : ℕ) (b : Module.Basis (Fin n) ℤ Λ) (f : Fin k → Fin n),
      Function.Injective f ∧ Submodule.span ℤ (Set.range fun i => b (f i)) = N := by sorry
