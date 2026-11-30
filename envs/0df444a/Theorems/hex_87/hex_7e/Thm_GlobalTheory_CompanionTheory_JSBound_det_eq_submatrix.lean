-- Prove2me | Theorems.hex_87.hex_7e.Thm_GlobalTheory_CompanionTheory_JSBound_det_eq_submatrix
-- name    : GlobalTheory.CompanionTheory.JSBound.det_eq_submatrix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:51:57.315286+00:00
-- url     : https://prove2.me/theorems/877e8126-7101-5c0a-8b7f-7c2c2eb3099d
-- title:
--   JSBound: det eq submatrix
-- statement:
--   The JSBound construction uses the det eq submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L131-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L131-L152

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.JSBound.det_eq_submatrix {k : ℕ} (hk : k + 1 ≤ n) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i j : Fin n, k + 1 ≤ (i : ℕ) → M i j = (1 : Matrix (Fin n) (Fin n) F) i j) :
    M.det = (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by sorry
