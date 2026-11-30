-- Prove2me | Theorems.hex_78.hex_04.Thm_GlobalTheory_CompanionTheory_TyFinAL_cutE_lt
-- name    : GlobalTheory.CompanionTheory.TyFinAL.cutE_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:29:29.534254+00:00
-- url     : https://prove2.me/theorems/780481bb-d113-48e6-bf4c-b194779ffb9c
-- title:
--   Ty Fin AL: cut E lt
-- statement:
--   The Ty Fin AL construction uses the cut E lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClauseAToL.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClauseAToL.lean#L27-L36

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

theorem GlobalTheory.CompanionTheory.TyFinAL.cutE_lt (K : Type) [Field K] [Fintype K] [DecidableEq K] (N k : ℕ) :
    IsPatChar (fun i j : Fin N => i < j) (cutE K N k) := by sorry
