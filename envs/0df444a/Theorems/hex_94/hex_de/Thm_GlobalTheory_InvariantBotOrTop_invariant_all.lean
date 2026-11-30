-- Prove2me | Theorems.hex_94.hex_de.Thm_GlobalTheory_InvariantBotOrTop_invariant_all
-- name    : GlobalTheory.InvariantBotOrTop.invariant_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:55:17.490096+00:00
-- url     : https://prove2.me/theorems/94de76cb-a1ac-426d-b8d5-1f2e20e34782
-- title:
--   Invariant Bot Or Top: invariant all
-- statement:
--   The Invariant Bot Or Top construction uses the invariant all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantAll.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantAll.lean#L7-L33

import Mathlib
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InvariantBotOrTop
open Matrix

theorem GlobalTheory.InvariantBotOrTop.invariant_all {Γ k K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}
    (M : Γ → Matrix (Fin r) (Fin r) k) (hM : Submodule.span k (Set.range M) = ⊤)
    (W : Submodule K (Fin r → K))
    (hW : ∀ g, ∀ x ∈ W, (M g).map (algebraMap k K) *ᵥ x ∈ W) (A : Matrix (Fin r) (Fin r) k) :
    ∀ x ∈ W, A.map (algebraMap k K) *ᵥ x ∈ W := by sorry
