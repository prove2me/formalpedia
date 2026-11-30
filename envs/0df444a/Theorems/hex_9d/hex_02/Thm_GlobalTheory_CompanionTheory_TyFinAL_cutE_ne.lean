-- Prove2me | Theorems.hex_9d.hex_02.Thm_GlobalTheory_CompanionTheory_TyFinAL_cutE_ne
-- name    : GlobalTheory.CompanionTheory.TyFinAL.cutE_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:30:50.461268+00:00
-- url     : https://prove2.me/theorems/9d028a9c-1629-44a2-b3a0-b2d21f421858
-- title:
--   Ty Fin AL: cut E ne
-- statement:
--   The Ty Fin AL construction uses the cut E ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClauseAToL.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClauseAToL.lean#L22-L25

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_66.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
import Definitions.hex_bc.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowToColumnReduction
import Definitions.hex_c7.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardJPat
import Definitions.hex_86.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClauseAToL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFinAL
open ReciprocityTheory.Ty.Fin.Lq

theorem GlobalTheory.CompanionTheory.TyFinAL.cutE_ne (K : Type) [Field K] [Fintype K] [DecidableEq K] {N k : ℕ} {i j : Fin N}
    (h : cutE K N k i j ≠ 0) : (j : ℕ) = i + 1 ∧ (j : ℕ) ≠ k := by sorry
