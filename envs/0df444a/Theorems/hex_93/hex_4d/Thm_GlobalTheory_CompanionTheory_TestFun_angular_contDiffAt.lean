-- Prove2me | Theorems.hex_93.hex_4d.Thm_GlobalTheory_CompanionTheory_TestFun_angular_contDiffAt
-- name    : GlobalTheory.CompanionTheory.TestFun.angular_contDiffAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:09:45.502719+00:00
-- url     : https://prove2.me/theorems/934dd6fe-aedb-5389-a0b3-2cc932a5c784
-- title:
--   Test Fun: angular cont Diff At
-- statement:
--   The Test Fun construction uses the angular cont Diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BumpProfileEqZeroOfLtHalf.lean#L94-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BumpProfileEqZeroOfLtHalf.lean#L94-L105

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

theorem GlobalTheory.CompanionTheory.TestFun.angular_contDiffAt {ι : Type} [Fintype ι] (i₀ : ι) (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (y : ι → ℝ) (hy : 0 < sqSum y) : ContDiffAt ℝ (⊤ : ℕ∞) (angular i₀ m δ hδ) y := by sorry
