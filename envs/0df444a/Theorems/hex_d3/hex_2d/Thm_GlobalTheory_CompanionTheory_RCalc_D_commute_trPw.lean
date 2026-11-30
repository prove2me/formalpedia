-- Prove2me | Theorems.hex_d3.hex_2d.Thm_GlobalTheory_CompanionTheory_RCalc_D_commute_trPw
-- name    : GlobalTheory.CompanionTheory.RCalc.D_commute_trPw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:09:24.561825+00:00
-- url     : https://prove2.me/theorems/d32dab4f-6e2d-5c73-8a4b-019118e65436
-- title:
--   RCalc: D commute tr Pw
-- statement:
--   The RCalc construction uses the D commute tr Pw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L208-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L208-L223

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

theorem GlobalTheory.CompanionTheory.RCalc.D_commute_trPw (hb : ∀ X Y, D X * D Y - D Y * D X = D (X * Y - Y * X))
    (hs : ∀ (r : ℝ) X, D ((r : ℂ) • X) = (r : ℂ) • D X) (s : Bool) (m : ℕ) (X : Mat n) :
    Commute (D X) (∑ c, Pw (Tc D s) m c c) := by sorry
