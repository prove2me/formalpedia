-- Prove2me | Theorems.hex_52.hex_34.Thm_GlobalTheory_CompanionTheory_TestBump_contDiff_smallF
-- name    : GlobalTheory.CompanionTheory.TestBump.contDiff_smallF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:05:32.83405+00:00
-- url     : https://prove2.me/theorems/5234ade0-d584-4dc4-9562-32634e228269
-- title:
--   Test Bump: cont Diff small F
-- statement:
--   The Test Bump construction uses the cont Diff small F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasCompactSupportSmallF.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasCompactSupportSmallF.lean#L88-L89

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

theorem GlobalTheory.CompanionTheory.TestBump.contDiff_smallF {n : ℕ∞} : ContDiff ℝ (n : WithTop ℕ∞) smallF := by sorry
