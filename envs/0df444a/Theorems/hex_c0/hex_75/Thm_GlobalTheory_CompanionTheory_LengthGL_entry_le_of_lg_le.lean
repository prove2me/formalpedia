-- Prove2me | Theorems.hex_c0.hex_75.Thm_GlobalTheory_CompanionTheory_LengthGL_entry_le_of_lg_le
-- name    : GlobalTheory.CompanionTheory.LengthGL.entry_le_of_lg_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:16:23.485779+00:00
-- url     : https://prove2.me/theorems/c0757592-b5e9-4f9a-88a7-6978334e469f
-- title:
--   Length GL: entry le of lg le
-- statement:
--   The Length GL construction uses the entry le of lg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFunctionFactsHold.lean#L91-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFunctionFactsHold.lean#L91-L103

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LengthGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LengthGL.entry_le_of_lg_le {R : ℝ} {y : Mat n} (hy : lg y ≤ R) :
    (∀ a b, ‖y a b‖ ≤ Real.exp R) ∧ ∀ a b, ‖y⁻¹ a b‖ ≤ Real.exp R := by sorry
