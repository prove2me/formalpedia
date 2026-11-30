-- Prove2me | Theorems.hex_58.hex_4e.Thm_GlobalTheory_CompanionTheory_LevelCompress_lowCount_lt
-- name    : GlobalTheory.CompanionTheory.LevelCompress.lowCount_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:50:12.630485+00:00
-- url     : https://prove2.me/theorems/584e4b75-0d56-522a-9a66-95be1c30b7b1
-- title:
--   Level Compress: low Count lt
-- statement:
--   The Level Compress construction uses the low Count lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealCompression.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealCompression.lean#L14-L18

import Mathlib
import Definitions.hex_29.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsCoreMod
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevelCompress
open PositivityTheory.RgBcC.RealD
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LevelCompress.lowCount_lt (lev : Fin n → ℕ) (a : Fin n) : lowCount lev a < n := by sorry
