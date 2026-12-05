-- Prove2me | Theorems.hex_c5.hex_d5.Thm_GlobalTheory_T_mvPowerSeries_eval_trunc_subst_eq_sum
-- name    : GlobalTheory.T.mvPowerSeries_eval_trunc_subst_eq_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:38:34.022105+00:00
-- url     : https://prove2.me/theorems/c5d5ef06-8ded-5d42-a0a6-3453e6901adf
-- title:
--   T: mv Power Series eval trunc subst eq sum
-- statement:
--   The T construction uses the mv Power Series eval trunc subst eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesEvalTruncSubstEqSumStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesEvalTruncSubstEqSumStatement.lean#L6-L7

import Mathlib
import Definitions.hex_81.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesEvalTruncSubstEqSum
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_8c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesEvalTruncSubstEqSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mvPowerSeries_eval_trunc_subst_eq_sum : ∀ (B Q : Type) [CommRing B] [CommRing Q] [Algebra B Q] (σ τ : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (z : σ → B) (u : τ → MvPowerSeries σ B), (∀ j, constantCoeff (u j) = 0) → ∀ (g : MvPowerSeries τ Q) (n : σ →₀ ℕ) (S : Finset (τ →₀ ℕ)), (∀ α : τ →₀ ℕ, α.degree ≤ n.degree → α ∈ S) → MvPolynomial.eval (fun i => algebraMap B Q (z i)) (trunc' Q n (subst (up Q u) g)) = ∑ α ∈ S, coeff α g * algebraMap B Q (MvPolynomial.eval z (trunc' B n (α.prod fun j e => u j ^ e))) := by sorry
