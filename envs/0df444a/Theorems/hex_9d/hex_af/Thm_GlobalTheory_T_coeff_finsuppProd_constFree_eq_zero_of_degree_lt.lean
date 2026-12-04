-- Prove2me | Theorems.hex_9d.hex_af.Thm_GlobalTheory_T_coeff_finsuppProd_constFree_eq_zero_of_degree_lt
-- name    : GlobalTheory.T.coeff_finsuppProd_constFree_eq_zero_of_degree_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:47:58.037657+00:00
-- url     : https://prove2.me/theorems/9daf6ee2-29b5-5035-827e-6a5070a9abc0
-- title:
--   T: coeff finsupp Prod const Free eq zero of degree lt
-- statement:
--   The T construction uses the coeff finsupp Prod const Free eq zero of degree lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFinsuppProdConstFreeEqZeroOfDegreeLtStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFinsuppProdConstFreeEqZeroOfDegreeLtStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c5.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFinsuppProdConstFreeEqZeroOfDegreeLt
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_a7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFinsuppProdConstFreeEqZeroOfDegreeLtStatement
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

theorem GlobalTheory.T.coeff_finsuppProd_constFree_eq_zero_of_degree_lt : ∀ (R : Type) [CommRing R] (σ τ : Type) (u : τ → MvPowerSeries σ R), (∀ j, constantCoeff (u j) = 0) → ∀ (α : τ →₀ ℕ) (β : σ →₀ ℕ), β.degree < α.degree → coeff β (α.prod fun j e => u j ^ e) = 0 := by sorry
