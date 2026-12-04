-- Prove2me | Theorems.hex_62.hex_c7.Thm_P2M_GlobalTheory_DivSub_eval_trunc__subst_eq_sum_78145c9a5ac0
-- name    : P2M_GlobalTheory_DivSub_eval_trunc__subst_eq_sum_78145c9a5ac0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:34.385294+00:00
-- url     : https://prove2.me/theorems/62c7877a-2e11-54d3-9694-bd7e6b63f022
-- title:
--   P2 M Global Theory Div Sub eval trunc  subst eq sum 78145c9a5ac0: P2 M Global Theory Div Sub eval trunc  subst eq sum 78145c9a5ac0
-- statement:
--   The P2 M Global Theory Div Sub eval trunc  subst eq sum 78145c9a5ac0 construction uses the P2 M Global Theory Div Sub eval trunc  subst eq sum 78145c9a5ac0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesEvalTruncSubstEqSum.lean#L28-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesEvalTruncSubstEqSum.lean#L28-L66

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_a7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFinsuppProdConstFreeEqZeroOfDegreeLtStatement
import Definitions.hex_81.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesEvalTruncSubstEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.DivSub

theorem P2M_GlobalTheory_DivSub_eval_trunc__subst_eq_sum_78145c9a5ac0 :
    ∀ (B Q : Type) [CommRing B] [CommRing Q] [Algebra B Q] (σ τ : Type) [Fintype σ] [DecidableEq σ]
      [Fintype τ] [DecidableEq τ] (z : σ → B) (u : τ → MvPowerSeries σ B),
      (∀ j, constantCoeff (u j) = 0) → ∀ (g : MvPowerSeries τ Q) (n : σ →₀ ℕ)
      (S : Finset (τ →₀ ℕ)), (∀ α : τ →₀ ℕ, α.degree ≤ n.degree → α ∈ S) →
      MvPolynomial.eval (fun i => algebraMap B Q (z i)) (trunc' Q n (subst (up Q u) g)) =
        ∑ α ∈ S, coeff α g *
          algebraMap B Q (MvPolynomial.eval z (trunc' B n (α.prod fun j e => u j ^ e))) := by sorry

alias «GlobalTheory».«DivSub».«eval_trunc'_subst_eq_sum» := P2M_GlobalTheory_DivSub_eval_trunc__subst_eq_sum_78145c9a5ac0
