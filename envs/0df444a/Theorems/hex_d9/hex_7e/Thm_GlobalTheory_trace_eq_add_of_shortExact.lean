-- Prove2me | Theorems.hex_d9.hex_7e.Thm_GlobalTheory_trace_eq_add_of_shortExact
-- name    : GlobalTheory.trace_eq_add_of_shortExact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T23:23:45.331794+00:00
-- url     : https://prove2.me/theorems/d97e8179-f704-4293-a7b8-4fb2d32e727f
-- title:
--   Global Theory: trace eq add of short Exact
-- statement:
--   The Global Theory construction uses the trace eq add of short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CharacterTheory/LinearMapShortExactCommute.lean#L5-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CharacterTheory/LinearMapShortExactCommute.lean#L5-L47

import Mathlib
import Definitions.hex_75.hex_21.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_LinearMapShortExactCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.trace_eq_add_of_shortExact (K : Type) [Field K]
    (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (i : U →ₗ[K] V) (p : V →ₗ[K] W) (a : U →ₗ[K] U) (b : V →ₗ[K] V) (c : W →ₗ[K] W)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (hb : b ∘ₗ i = i ∘ₗ a) (hc : p ∘ₗ b = c ∘ₗ p) :
    LinearMap.trace K V b = LinearMap.trace K U a + LinearMap.trace K W c := by sorry
