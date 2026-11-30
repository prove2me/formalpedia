-- Prove2me | Theorems.hex_c8.hex_6d.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_cM_eq_of
-- name    : GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent.cM_eq_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:52:00.836921+00:00
-- url     : https://prove2.me/theorems/c86d1568-d6db-5f32-9bad-c6693cd7890a
-- title:
--   Column Unipotent: c M eq of
-- statement:
--   The Column Unipotent construction uses the c M eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CMEqZeroOfNe.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CMEqZeroOfNe.lean#L17-L20

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fa.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CMEqZeroOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent
variable {F : Type} [Field F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent.cM_eq_of {k : ℕ} (x : Fin (k + 1) → F) {i j : Fin n} (hj : (j : ℕ) = k + 1)
    (hi : (i : ℕ) < k + 1) : cM n k x i j = x ⟨i, hi⟩ := by sorry
