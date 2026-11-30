-- Prove2me | Theorems.hex_89.hex_88.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_resolvent_function_vanishes_at_infinity
-- name    : GlobalTheory.CompanionTheory.WaveFc.Asm.resolvent_function_vanishes_at_infinity
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:01:43.568059+00:00
-- url     : https://prove2.me/theorems/898800d6-137f-5baa-9004-41ed4cc73b60
-- title:
--   Asm: resolvent function vanishes at infinity
-- statement:
--   The Asm construction uses the resolvent function vanishes at infinity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean#L215-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean#L215-L229

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveFc.Asm.resolvent_function_vanishes_at_infinity : Continuous rf ∧ Tendsto rf (cocompact ℝ) (𝓝 0) := by sorry
