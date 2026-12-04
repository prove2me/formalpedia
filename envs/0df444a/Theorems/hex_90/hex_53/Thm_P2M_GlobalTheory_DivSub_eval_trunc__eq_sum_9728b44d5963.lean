-- Prove2me | Theorems.hex_90.hex_53.Thm_P2M_GlobalTheory_DivSub_eval_trunc__eq_sum_9728b44d5963
-- name    : P2M_GlobalTheory_DivSub_eval_trunc__eq_sum_9728b44d5963
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:41.534794+00:00
-- url     : https://prove2.me/theorems/9053a57e-1792-5e65-aff5-87435f1fc50d
-- title:
--   P2 M Global Theory Div Sub eval trunc  eq sum 9728b44d5963: P2 M Global Theory Div Sub eval trunc  eq sum 9728b44d5963
-- statement:
--   The P2 M Global Theory Div Sub eval trunc  eq sum 9728b44d5963 construction uses the P2 M Global Theory Div Sub eval trunc  eq sum 9728b44d5963 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesEvalTruncSubstEqSum.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesEvalTruncSubstEqSum.lean#L13-L26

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

theorem P2M_GlobalTheory_DivSub_eval_trunc__eq_sum_9728b44d5963 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (w : σ → R)
    (n : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    MvPolynomial.eval w (trunc' R n f) = ∑ β ∈ Finset.Iic n, coeff β f * ∏ i ∈ β.support, w i ^ β i := by sorry

alias «GlobalTheory».«DivSub».«eval_trunc'_eq_sum» := P2M_GlobalTheory_DivSub_eval_trunc__eq_sum_9728b44d5963
