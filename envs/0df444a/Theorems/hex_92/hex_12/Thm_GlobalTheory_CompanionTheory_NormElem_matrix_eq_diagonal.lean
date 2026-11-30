-- Prove2me | Theorems.hex_92.hex_12.Thm_GlobalTheory_CompanionTheory_NormElem_matrix_eq_diagonal
-- name    : GlobalTheory.CompanionTheory.NormElem.matrix_eq_diagonal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:18.06383+00:00
-- url     : https://prove2.me/theorems/92122561-6aca-50ec-9070-a50e82c7bd5b
-- title:
--   Norm Elem: matrix eq diagonal
-- statement:
--   The Norm Elem construction uses the matrix eq diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriOrbitalComparison.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriOrbitalComparison.lean#L23-L28

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_08.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriOrbitalComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormElem
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.NormElem.matrix_eq_diagonal {M : Matrix (Fin n) (Fin n) F} (h : ∀ i j : Fin n, i ≠ j → M i j = 0) :
    M = Matrix.diagonal (fun i => M i i) := by sorry
