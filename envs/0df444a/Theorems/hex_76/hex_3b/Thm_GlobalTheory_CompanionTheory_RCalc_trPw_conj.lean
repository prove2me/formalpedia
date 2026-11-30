-- Prove2me | Theorems.hex_76.hex_3b.Thm_GlobalTheory_CompanionTheory_RCalc_trPw_conj
-- name    : GlobalTheory.CompanionTheory.RCalc.trPw_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:09:57.453466+00:00
-- url     : https://prove2.me/theorems/763be6e0-ac7b-5b13-8ebe-dd316ff41975
-- title:
--   RCalc: tr Pw conj
-- statement:
--   The RCalc construction uses the tr Pw conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L261-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L261-L304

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

theorem GlobalTheory.CompanionTheory.RCalc.trPw_conj (hs : ∀ (r : ℝ) X, D ((r : ℂ) • X) = (r : ℂ) • D X) (s : Bool) (m : ℕ) {ρ : A} {y x : Mat n}
    (hyx : y * x = 1) (hρ : ∀ X, D X * ρ = ρ * D (y * X * x)) :
    (∑ c, Pw (Tc D s) m c c) * ρ = ρ * ∑ c, Pw (Tc D s) m c c := by sorry
