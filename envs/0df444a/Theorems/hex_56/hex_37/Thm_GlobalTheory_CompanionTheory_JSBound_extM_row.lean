-- Prove2me | Theorems.hex_56.hex_37.Thm_GlobalTheory_CompanionTheory_JSBound_extM_row
-- name    : GlobalTheory.CompanionTheory.JSBound.extM_row
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:51:57.997179+00:00
-- url     : https://prove2.me/theorems/5637d6e5-cc75-5675-9544-999543beb998
-- title:
--   JSBound: ext M row
-- statement:
--   The JSBound construction uses the ext M row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L242-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L242-L244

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

theorem GlobalTheory.CompanionTheory.JSBound.extM_row {k : ℕ} (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (i j : Fin n)
    (hi : k + 1 ≤ (i : ℕ)) : extM n t i j = (1 : Matrix (Fin n) (Fin n) F) i j := by sorry
