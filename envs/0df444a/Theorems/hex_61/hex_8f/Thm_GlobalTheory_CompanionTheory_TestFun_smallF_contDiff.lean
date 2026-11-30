-- Prove2me | Theorems.hex_61.hex_8f.Thm_GlobalTheory_CompanionTheory_TestFun_smallF_contDiff
-- name    : GlobalTheory.CompanionTheory.TestFun.smallF_contDiff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:13:52.346975+00:00
-- url     : https://prove2.me/theorems/618fd60b-1011-5b15-9b90-318f9704ef8a
-- title:
--   Test Fun: small F cont Diff
-- statement:
--   The Test Fun construction uses the small F cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BumpProfileEqZeroOfLtHalf.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BumpProfileEqZeroOfLtHalf.lean#L112-L117

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_be.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpProfileEqZeroOfLtHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TestFun

theorem GlobalTheory.CompanionTheory.TestFun.smallF_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (smallF m) := by sorry
