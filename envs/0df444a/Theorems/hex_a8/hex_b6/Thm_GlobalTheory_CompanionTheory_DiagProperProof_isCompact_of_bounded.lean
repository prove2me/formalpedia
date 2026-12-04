-- Prove2me | Theorems.hex_a8.hex_b6.Thm_GlobalTheory_CompanionTheory_DiagProperProof_isCompact_of_bounded
-- name    : GlobalTheory.CompanionTheory.DiagProperProof.isCompact_of_bounded
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:36:58.72049+00:00
-- url     : https://prove2.me/theorems/a8b6b3d6-6f6a-5d1d-b905-59da2bacfa46
-- title:
--   Diag Proper Proof: is Compact of bounded
-- statement:
--   The Diag Proper Proof construction uses the is Compact of bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactOfBounded.lean#L126-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactOfBounded.lean#L126-L140

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_57.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOfBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiagProperProof
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ) _

theorem GlobalTheory.CompanionTheory.DiagProperProof.isCompact_of_bounded {S : Set (GL (Fin n) ℂ)} (hS : IsClosed S) (R : ℝ)
    (h : ∀ x ∈ S, ∀ i j, ‖x.val i j‖ ≤ R ∧ ‖(x⁻¹ : GL (Fin n) ℂ).val i j‖ ≤ R) : IsCompact S := by sorry
