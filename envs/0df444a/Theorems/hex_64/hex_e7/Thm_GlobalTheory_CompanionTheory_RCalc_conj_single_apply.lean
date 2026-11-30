-- Prove2me | Theorems.hex_64.hex_e7.Thm_GlobalTheory_CompanionTheory_RCalc_conj_single_apply
-- name    : GlobalTheory.CompanionTheory.RCalc.conj_single_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:10:57.877483+00:00
-- url     : https://prove2.me/theorems/64e72e82-f84b-5dde-b54b-f26dc7f590f8
-- title:
--   RCalc: conj single apply
-- statement:
--   The RCalc construction uses the conj single apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L255-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L255-L259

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
variable {A : Type*} [Ring A] [Algebra ℂ A] {D : Mat n →+ A}

theorem GlobalTheory.CompanionTheory.RCalc.conj_single_apply (y x : Mat n) (a b c d : Fin n) : (y * Matrix.single a b (1 : ℂ) * x) c d = y c a * x b d := by sorry
