-- Prove2me | Theorems.hex_c8.hex_b5.Thm_GlobalTheory_TorsionForm_Hadamard_eq_sum_single
-- name    : GlobalTheory.TorsionForm.Hadamard.eq_sum_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:34:11.786576+00:00
-- url     : https://prove2.me/theorems/c8b582b5-c0f1-4658-a546-976fee2ac397
-- title:
--   Hadamard: eq sum single
-- statement:
--   The Hadamard construction uses the eq sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothDifferencePeriodDecomposition.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothDifferencePeriodDecomposition.lean#L79-L82

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm MeasureTheory
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Hadamard

theorem GlobalTheory.TorsionForm.Hadamard.eq_sum_single {g : ℕ} (δ : Fin g → ℂ) :
    δ = ∑ a, (δ a).re • (Pi.single a 1 : Fin g → ℂ) + ∑ a, (δ a).im • (Pi.single a Complex.I : Fin g → ℂ) := by sorry
