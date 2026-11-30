-- Prove2me | Theorems.hex_61.hex_c9.Thm_GlobalTheory_CompanionTheory_TyFinAL_cutE_col
-- name    : GlobalTheory.CompanionTheory.TyFinAL.cutE_col
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:28:42.662533+00:00
-- url     : https://prove2.me/theorems/61c90f4f-4768-53dc-923b-642c119f6063
-- title:
--   Ty Fin AL: cut E col
-- statement:
--   The Ty Fin AL construction uses the cut E col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClauseAToL.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClauseAToL.lean#L38-L41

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

theorem GlobalTheory.CompanionTheory.TyFinAL.cutE_col (K : Type) [Field K] [Fintype K] [DecidableEq K] (N k : ℕ) :
    IsPatChar (colPat N k) (cutE K N k) := by sorry
