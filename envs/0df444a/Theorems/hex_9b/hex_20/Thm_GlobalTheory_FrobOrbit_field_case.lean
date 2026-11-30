-- Prove2me | Theorems.hex_9b.hex_20.Thm_GlobalTheory_FrobOrbit_field_case
-- name    : GlobalTheory.FrobOrbit.field_case
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:49:36.467141+00:00
-- url     : https://prove2.me/theorems/9b20f9d8-33a1-5976-8cca-dab91b4bcf66
-- title:
--   Frob Orbit: field case
-- statement:
--   The Frob Orbit construction uses the field case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomKerEqIffFrobeniusTwist.lean#L20-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomKerEqIffFrobeniusTwist.lean#L20-L94

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_7a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomKerEqIffFrobeniusTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FrobOrbit

theorem GlobalTheory.FrobOrbit.field_case (K k : Type) [Field K] [Fintype K] [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] (f : K →+* k) (h : ℕ) (hh : 0 < h) (hc : Fintype.card K = p ^ h) :
    (∀ a, f a ^ p ^ h = f a) ∧ (∀ x : k, x ^ p ^ h = x → ∃ a, f a = x) ∧
    (∀ s t : ℕ, s < h → t < h → (∀ a, f a ^ p ^ s = f a ^ p ^ t) → s = t) ∧
    ∀ g : K →+* k, ∃ s : ℕ, s < h ∧ ∀ a, g a = f a ^ p ^ s := by sorry
