-- Prove2me | Theorems.hex_7d.hex_d7.Thm_GlobalTheory_CompanionTheory_JSBound_exists_ext
-- name    : GlobalTheory.CompanionTheory.JSBound.exists_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:51:57.658373+00:00
-- url     : https://prove2.me/theorems/7dd764f7-a832-50a4-a54f-f8c83cf53cd4
-- title:
--   JSBound: exists ext
-- statement:
--   The JSBound construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L280-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L280-L290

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

theorem GlobalTheory.CompanionTheory.JSBound.exists_ext {k : ℕ} (hk : k + 1 < n) (t : GL (Fin (k + 1)) F) :
    ∃ g : GL (Fin n) F, (g : Matrix (Fin n) (Fin n) F) =
      extM n (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F) := by sorry
