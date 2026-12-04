-- Prove2me | Theorems.hex_7f.hex_a7.Thm_GlobalTheory_CompanionTheory_MoveCell_exists_Y
-- name    : GlobalTheory.CompanionTheory.MoveCell.exists_Y
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:00:35.833266+00:00
-- url     : https://prove2.me/theorems/7fa7f8e4-4510-5ba4-8c47-dc60374dc59f
-- title:
--   Move Cell: exists Y
-- statement:
--   The Move Cell construction uses the exists Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L45-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L45-L65

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
import Definitions.hex_32.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteBadScalar
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.MoveCell.exists_Y {Ω : Type} [Field Ω] (τ : ℚ → Ω) (hτ : Function.Injective τ) (c d a b : Matrix n n Ω)
    (h : c * a + d * b = 1) : ∃ Y : Matrix n n Ω, (c - d * Y).det ≠ 0 := by sorry
