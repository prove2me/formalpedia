-- Prove2me | Theorems.hex_ce.hex_4b.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_centralizer
-- name    : GlobalTheory.FiniteLengthCommutant.finiteDimensional_centralizer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:32:06.190872+00:00
-- url     : https://prove2.me/theorems/ce4b19c6-04ea-4201-a981-d58e609892c1
-- title:
--   Finite Length Commutant: finite Dimensional centralizer
-- statement:
--   The Finite Length Commutant construction uses the finite Dimensional centralizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L183-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L183-L206

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant

theorem GlobalTheory.FiniteLengthCommutant.finiteDimensional_centralizer : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (S : Set (Module.End ℂ V)),
    Module.rank ℂ V ≤ Cardinal.aleph0 →
    (∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ V), StrictMono N → (∀ i, ∀ s ∈ S, ∀ x ∈ N i, s x ∈ N i) → m ≤ L) →
    FiniteDimensional ℂ (Subalgebra.centralizer ℂ S) := by sorry
