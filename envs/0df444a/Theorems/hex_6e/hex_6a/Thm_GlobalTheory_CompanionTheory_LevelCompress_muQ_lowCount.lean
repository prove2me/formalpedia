-- Prove2me | Theorems.hex_6e.hex_6a.Thm_GlobalTheory_CompanionTheory_LevelCompress_muQ_lowCount
-- name    : GlobalTheory.CompanionTheory.LevelCompress.muQ_lowCount
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:01.819585+00:00
-- url     : https://prove2.me/theorems/6e6a520d-56c8-5b7d-8f27-1e2373a8c4aa
-- title:
--   Level Compress: mu Q low Count
-- statement:
--   The Level Compress construction uses the mu Q low Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealCompression.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealCompression.lean#L53-L55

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

theorem GlobalTheory.CompanionTheory.LevelCompress.muQ_lowCount (lam : Fin n → ℤ) (lev : Fin n → ℕ) : muQ lam (lowCount lev) = muQ lam lev := by sorry
