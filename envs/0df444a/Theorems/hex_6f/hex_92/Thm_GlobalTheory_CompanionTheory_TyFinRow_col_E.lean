-- Prove2me | Theorems.hex_6f.hex_92.Thm_GlobalTheory_CompanionTheory_TyFinRow_col_E
-- name    : GlobalTheory.CompanionTheory.TyFinRow.col_E
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:28:41.669518+00:00
-- url     : https://prove2.me/theorems/6f927b96-2119-55ce-89e6-6428dcb275d7
-- title:
--   Ty Fin Row: col E
-- statement:
--   The Ty Fin Row construction uses the col E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowToColumnReduction.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowToColumnReduction.lean#L61-L69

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

theorem GlobalTheory.CompanionTheory.TyFinRow.col_E {m j N : ℕ} (h : m + j = N) (ho : 0 ≤ m) :
    (fun x y => cutE K N j (eo h ho x) (eo h ho y)) = chainE K m j := by sorry
