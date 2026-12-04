-- Prove2me | Theorems.hex_8a.hex_13.Thm_P2M_GlobalTheory_T_coeff_subst_eq_zero_of_degree_lt__9c6a194a806b
-- name    : P2M_GlobalTheory_T_coeff_subst_eq_zero_of_degree_lt__9c6a194a806b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:58.626795+00:00
-- url     : https://prove2.me/theorems/8a1371fd-d073-57a1-871a-e3c609d12126
-- title:
--   P2 M Global Theory T coeff subst eq zero of degree lt  9c6a194a806b: P2 M Global Theory T coeff subst eq zero of degree lt  9c6a194a806b
-- statement:
--   The P2 M Global Theory T coeff subst eq zero of degree lt  9c6a194a806b construction uses the P2 M Global Theory T coeff subst eq zero of degree lt  9c6a194a806b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstEqZeroOfDegreeLtStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstEqZeroOfDegreeLtStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegreeLt
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_a3.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegreeLtStatement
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

theorem P2M_GlobalTheory_T_coeff_subst_eq_zero_of_degree_lt__9c6a194a806b : ∀ (R : Type) [CommRing R] (σ τ : Type) [Fintype σ] (u : σ → MvPowerSeries τ R) (f : MvPowerSeries σ R) (M : ℕ), (∀ i, constantCoeff (u i) = 0) → (∀ α : σ →₀ ℕ, α.degree < M → coeff α f = 0) → ∀ β : τ →₀ ℕ, β.degree < M → coeff β (subst u f) = 0 := by sorry

alias «GlobalTheory».«T».«coeff_subst_eq_zero_of_degree_lt'» := P2M_GlobalTheory_T_coeff_subst_eq_zero_of_degree_lt__9c6a194a806b
