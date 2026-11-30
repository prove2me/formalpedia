-- Prove2me | Theorems.hex_d4.hex_0d.Thm_GlobalTheory_CompanionTheory_TestFun_hasCompactSupport_of_sqSum
-- name    : GlobalTheory.CompanionTheory.TestFun.hasCompactSupport_of_sqSum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:09:52.838248+00:00
-- url     : https://prove2.me/theorems/d40d79b4-a2a8-55b7-bccc-a66d460ec4ff
-- title:
--   Test Fun: has Compact Support of sq Sum
-- statement:
--   The Test Fun construction uses the has Compact Support of sq Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BumpProfileEqZeroOfLtHalf.lean#L41-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BumpProfileEqZeroOfLtHalf.lean#L41-L57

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

theorem GlobalTheory.CompanionTheory.TestFun.hasCompactSupport_of_sqSum {ι : Type} [Fintype ι] {F : (ι → ℝ) → ℝ}
    (h : ∀ y, 2 < sqSum y → F y = 0) : HasCompactSupport F := by sorry
