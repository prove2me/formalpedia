-- Prove2me | Theorems.hex_98.hex_2c.Thm_GlobalTheory_invDer_coeff_eq_zero_of_degree_lt
-- name    : GlobalTheory.invDer_coeff_eq_zero_of_degree_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:12:29.17491+00:00
-- url     : https://prove2.me/theorems/982ce48c-78ef-526e-82d3-13f652f1c13d
-- title:
--   Global Theory: inv Der coeff eq zero of degree lt
-- statement:
--   The Global Theory construction uses the inv Der coeff eq zero of degree lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantDerivationCoeffEqZeroOfDegreeLt.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantDerivationCoeffEqZeroOfDegreeLt.lean#L10-L26

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegreeLt
import Definitions.hex_e4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstRestrictSumVariables
import Definitions.hex_c2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationCoeffEqZeroOfDegreeLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open GlobalTheory

theorem GlobalTheory.invDer_coeff_eq_zero_of_degree_lt :
    ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R),
      (∀ i, constantCoeff (μ i) = 0) → ∀ (u : Fin d → R) (F : MvPowerSeries (Fin d) R) (r : ℕ),
      (∀ α : Fin d →₀ ℕ, α.degree < r + 1 → coeff α F = 0) →
      ∀ α : Fin d →₀ ℕ, α.degree < r → coeff α (invDer μ u F) = 0 := by sorry
