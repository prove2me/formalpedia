-- Prove2me | Theorems.hex_75.hex_0a.Thm_GlobalTheory_CompanionTheory_DiagProperProof_aeval_diag
-- name    : GlobalTheory.CompanionTheory.DiagProperProof.aeval_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:37:08.493237+00:00
-- url     : https://prove2.me/theorems/750a0842-423f-5e9d-b9c2-07982ee7e011
-- title:
--   Diag Proper Proof: aeval diag
-- statement:
--   The Diag Proper Proof construction uses the aeval diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactOfBounded.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactOfBounded.lean#L57-L66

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

theorem GlobalTheory.CompanionTheory.DiagProperProof.aeval_diag (w : Fin n → ℂ) (f : ℂ[X]) :
    aeval (diagonal w) f = diagonal fun k => f.eval (w k) := by sorry
