-- Prove2me | Theorems.hex_9a.hex_69.Thm_GlobalTheory_CompanionTheory_TestBump_radial_zero_of_le
-- name    : GlobalTheory.CompanionTheory.TestBump.radial_zero_of_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:40:11.485278+00:00
-- url     : https://prove2.me/theorems/9a696181-b706-5837-9069-86e5c029ea8b
-- title:
--   Test Bump: radial zero of le
-- statement:
--   The Test Bump construction uses the radial zero of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasCompactSupportSmallF.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasCompactSupportSmallF.lean#L31-L35

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_e2.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportSmallF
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TestBump
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.CompanionTheory.TestBump.radial_zero_of_le {x : ℝ} (h : x ≤ 1 / 2) : radial x = 0 := by sorry
