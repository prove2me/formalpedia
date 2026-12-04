-- Prove2me | Theorems.hex_da.hex_e1.Thm_GlobalTheory_CompanionTheory_MoveCell_IsH_line
-- name    : GlobalTheory.CompanionTheory.MoveCell.IsH.line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:00:45.70061+00:00
-- url     : https://prove2.me/theorems/dae1510b-7587-5948-996d-d6309c6bfc07
-- title:
--   Is H: line
-- statement:
--   The Is H construction uses the line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L118-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L118-L122

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
import Definitions.hex_32.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteBadScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoveCell
open Matrix Polynomial
variable {n : Type} [Fintype n] [DecidableEq n] {E : Type} [Field E] [CharZero E]

theorem GlobalTheory.CompanionTheory.MoveCell.IsH.line {σ : E →+* E} {y h : Matrix n n E} (hy : IsH σ y) (hh : IsH σ h) (t : ℚ) :
    IsH σ (y + (t : E) • h) := by sorry
