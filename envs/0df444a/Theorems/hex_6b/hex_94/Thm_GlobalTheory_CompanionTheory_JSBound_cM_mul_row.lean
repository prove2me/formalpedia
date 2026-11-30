-- Prove2me | Theorems.hex_6b.hex_94.Thm_GlobalTheory_CompanionTheory_JSBound_cM_mul_row
-- name    : GlobalTheory.CompanionTheory.JSBound.cM_mul_row
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:51:57.283272+00:00
-- url     : https://prove2.me/theorems/6b943078-a4b1-5630-86e1-5d9b3c37fb1d
-- title:
--   JSBound: c M mul row
-- statement:
--   The JSBound construction uses the c M mul row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L196-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L196-L210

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

theorem GlobalTheory.CompanionTheory.JSBound.cM_mul_row {k : ℕ} (hk : k + 1 < n) (g : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i j : Fin n, k + 1 ≤ (i : ℕ) → g i j = (1 : Matrix (Fin n) (Fin n) F) i j)
    (y : Fin (k + 1) → F) : cM n k y * g = cM n k y := by sorry
