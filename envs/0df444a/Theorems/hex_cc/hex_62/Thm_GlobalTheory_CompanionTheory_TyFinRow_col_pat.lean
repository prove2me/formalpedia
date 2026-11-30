-- Prove2me | Theorems.hex_cc.hex_62.Thm_GlobalTheory_CompanionTheory_TyFinRow_col_pat
-- name    : GlobalTheory.CompanionTheory.TyFinRow.col_pat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:28:40.4867+00:00
-- url     : https://prove2.me/theorems/cc6256fb-74a7-5c74-99e8-1ee9c4801bd1
-- title:
--   Ty Fin Row: col pat
-- statement:
--   The Ty Fin Row construction uses the col pat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowToColumnReduction.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowToColumnReduction.lean#L52-L59

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_a5.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainIndependenceStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_bc.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowToColumnReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFinRow
variable (K : Type) [Field K] [Fintype K] [DecidableEq K]

theorem GlobalTheory.CompanionTheory.TyFinRow.col_pat {m j N : ℕ} (h : m + j = N) (ho : 0 ≤ m) :
    (fun x y => colPat N j (eo h ho x) (eo h ho y)) = chainPat m j 0 := by sorry
