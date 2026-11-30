-- Prove2me | Theorems.hex_87.hex_e1.Thm_GlobalTheory_exists_frob_at_place_over_prime
-- name    : GlobalTheory.exists_frob_at_place_over_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:50.038735+00:00
-- url     : https://prove2.me/theorems/87e10621-2418-4074-9f3e-679a067c8d05
-- title:
--   Global Theory: exists frob at place over prime
-- statement:
--   The Global Theory construction uses the exists frob at place over prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobAtPlaceOverPrime.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobAtPlaceOverPrime.lean#L7-L33

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_35.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobAtPlaceOverPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Pointwise NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.exists_frob_at_place_over_prime : ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω] {p : ℕ} [Fact p.Prime] (A : ValuationSubring Ω),
    A.valuation (p : Ω) < 1 → ∃ σ : Ω ≃ₐ[F] Ω, σ • A = A ∧ ∃ q : ℕ, q ≠ 1 ∧
      ∀ x : Ω, A.valuation x ≤ 1 → A.valuation (σ x - x ^ q) < 1 := by sorry
