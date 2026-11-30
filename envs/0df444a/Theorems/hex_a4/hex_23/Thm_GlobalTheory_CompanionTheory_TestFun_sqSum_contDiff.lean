-- Prove2me | Theorems.hex_a4.hex_23.Thm_GlobalTheory_CompanionTheory_TestFun_sqSum_contDiff
-- name    : GlobalTheory.CompanionTheory.TestFun.sqSum_contDiff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:41:54.646852+00:00
-- url     : https://prove2.me/theorems/a4235dfc-049e-56fc-8aa5-c29d3ea4519c
-- title:
--   Test Fun: sq Sum cont Diff
-- statement:
--   The Test Fun construction uses the sq Sum cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BumpProfileEqZeroOfLtHalf.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BumpProfileEqZeroOfLtHalf.lean#L27-L29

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

theorem GlobalTheory.CompanionTheory.TestFun.sqSum_contDiff {ι : Type} [Fintype ι] : ContDiff ℝ (⊤ : ℕ∞) (sqSum (ι := ι)) := by sorry
