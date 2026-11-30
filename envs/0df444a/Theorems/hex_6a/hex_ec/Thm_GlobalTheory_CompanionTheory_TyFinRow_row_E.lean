-- Prove2me | Theorems.hex_6a.hex_ec.Thm_GlobalTheory_CompanionTheory_TyFinRow_row_E
-- name    : GlobalTheory.CompanionTheory.TyFinRow.row_E
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:28:31.640079+00:00
-- url     : https://prove2.me/theorems/6aec647f-7bab-5bc7-bb6f-5445341ff753
-- title:
--   Ty Fin Row: row E
-- statement:
--   The Ty Fin Row construction uses the row E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowToColumnReduction.lean#L80-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowToColumnReduction.lean#L80-L88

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

theorem GlobalTheory.CompanionTheory.TyFinRow.row_E {m j N k a : ℕ} (h : m + j = N) (ho : a + 1 ≤ m) (hk : k = a + 1 + j) :
    (fun x y => rowE K N k a (eo h ho x) (eo h ho y)) = chainE K m j := by sorry
