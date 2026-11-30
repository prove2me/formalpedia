-- Prove2me | Theorems.hex_9c.hex_96.Thm_GlobalTheory_fibre_count_comap_mul
-- name    : GlobalTheory.fibre_count_comap_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:26:33.080019+00:00
-- url     : https://prove2.me/theorems/9c9675f1-6a58-4ed8-b55a-dd36f70bd0bd
-- title:
--   Global Theory: fibre count comap mul
-- statement:
--   The Global Theory construction uses the fibre count comap mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardComapMulFinsumEqFinsumFibres.lean#L8-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardComapMulFinsumEqFinsumFibres.lean#L8-L43

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardComapMulFinsumEqFinsumFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory

theorem GlobalTheory.fibre_count_comap_mul (G₀ G : Type) [Group G₀] [Group G] [Finite G₀] [Finite G]
    (ι : G₀ →* G) (H : Subgroup G) (T : G → ℂ)
    (hT : ∀ y, T y ≠ 0 → ∃ k p, p ∈ H ∧ y = ι k * p) :
    (Nat.card (H.comap ι) : ℂ) * ∑ᶠ y, T y = ∑ᶠ k : G₀, ∑ᶠ p : H, T (ι k * p) := by sorry
