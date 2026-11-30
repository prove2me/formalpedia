-- Prove2me | Theorems.hex_c0.hex_f2.Thm_GlobalTheory_CompanionTheory_MirFourier_exists_GL_lastRow_eq
-- name    : GlobalTheory.CompanionTheory.MirFourier.exists_GL_lastRow_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:48:48.001518+00:00
-- url     : https://prove2.me/theorems/c0f2d515-c767-5fda-a210-0935f31f65e0
-- title:
--   Mir Fourier: exists GL last Row eq
-- statement:
--   The Mir Fourier construction uses the exists GL last Row eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvertibleMatrixLastLineGiven.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvertibleMatrixLastLineGiven.lean#L12-L27

import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_42.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvertibleMatrixLastLineGiven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier

theorem GlobalTheory.CompanionTheory.MirFourier.exists_GL_lastRow_eq (k : Type) [Field k] (m : ℕ) (a : Fin (m + 1) → k) (ha : a ≠ 0) :
    ∃ g : GL (Fin (m + 1)) k, ∀ j, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (Fin.last m) j = a j := by sorry
