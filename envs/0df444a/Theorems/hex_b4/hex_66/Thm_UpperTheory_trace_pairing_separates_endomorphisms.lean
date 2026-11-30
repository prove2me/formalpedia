-- Prove2me | Theorems.hex_b4.hex_66.Thm_UpperTheory_trace_pairing_separates_endomorphisms
-- name    : UpperTheory.trace_pairing_separates_endomorphisms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:32:54.512127+00:00
-- url     : https://prove2.me/theorems/b466f6fa-cf7a-400f-a30a-84aebd13436d
-- title:
--   Upper Theory: trace pairing separates endomorphisms
-- statement:
--   The Upper Theory construction uses the trace pairing separates endomorphisms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TracePairingSeparatesEndomorphisms.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TracePairingSeparatesEndomorphisms.lean#L96-L100

import Mathlib
import Definitions.hex_94.hex_df.Def_Development_AutomorphicArithmetic_TwistedTraces_TracePairingSeparatesEndomorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators

theorem UpperTheory.trace_pairing_separates_endomorphisms :
    ∀ (r : ℕ) (X : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] (S : Fin r → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)] [∀ i, FiniteDimensional ℂ (S i)] [∀ i, Nontrivial (S i)] (c : ∀ i, Module.End ℂ (S i) →ₐ[ℂ] Module.End ℂ X), (∀ i j, i ≠ j → ∀ s t, Commute (c i s) (c j t)) → ∃ N : ℕ, ∀ t : ∀ i, Module.End ℂ (S i), LinearMap.trace ℂ X (List.ofFn fun i => c i (t i)).prod = N * ∏ i, LinearMap.trace ℂ (S i) (t i) := by sorry
