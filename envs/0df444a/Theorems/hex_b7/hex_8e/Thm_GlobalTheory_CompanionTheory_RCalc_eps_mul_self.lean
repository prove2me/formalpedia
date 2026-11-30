-- Prove2me | Theorems.hex_b7.hex_8e.Thm_GlobalTheory_CompanionTheory_RCalc_eps_mul_self
-- name    : GlobalTheory.CompanionTheory.RCalc.eps_mul_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:26:54.63338+00:00
-- url     : https://prove2.me/theorems/b78ed21a-eb03-4540-8ac9-15e6bb25f8cb
-- title:
--   RCalc: eps mul self
-- statement:
--   The RCalc construction uses the eps mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L82-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L82-L83

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CompanionTheory.RCalc.eps_mul_self (s : Bool) : eps s * eps s = -1 := by sorry
