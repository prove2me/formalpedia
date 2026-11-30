-- Prove2me | Theorems.hex_da.hex_ab.Thm_GlobalTheory_holomorphic_coordinates_in_holomorphic_frame
-- name    : GlobalTheory.holomorphic_coordinates_in_holomorphic_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:28:46.482033+00:00
-- url     : https://prove2.me/theorems/daabd93b-1df0-4ea1-920b-fd3355581d0b
-- title:
--   Global Theory: holomorphic coordinates in holomorphic frame
-- statement:
--   The Global Theory construction uses the holomorphic coordinates in holomorphic frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicPeriodMatrix.lean#L23-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicPeriodMatrix.lean#L23-L74

import Mathlib
import Definitions.hex_a2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicPeriodMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
open GlobalTheory

theorem GlobalTheory.holomorphic_coordinates_in_holomorphic_frame : ∀ (n g : ℕ) (U : Set (Fin n → ℂ))
    (E F : (Fin n → ℂ) → Fin g → Fin g → ℂ), DifferentiableOn ℂ E U → DifferentiableOn ℂ F U →
    (∀ s ∈ U, (Matrix.of fun k i => E s i k).det ≠ 0) →
    ∃ τ : (Fin n → ℂ) → Fin g → Fin g → ℂ, DifferentiableOn ℂ τ U ∧
      ∀ s ∈ U, ∀ j, F s j = ∑ i, τ s i j • E s i := by sorry
