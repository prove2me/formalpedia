-- Prove2me | Theorems.hex_d1.hex_1d.Thm_GlobalTheory_T_constantCoeff_iterate_p_invariantDerivation_mul
-- name    : GlobalTheory.T.constantCoeff_iterate_p_invariantDerivation_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:25:33.787221+00:00
-- url     : https://prove2.me/theorems/d11d3ad6-5a1a-5916-abb3-a0529c9f868c
-- title:
--   T: constant Coeff iterate p invariant Derivation mul
-- statement:
--   The T construction uses the constant Coeff iterate p invariant Derivation mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffIteratePInvariantDerivationMulStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffIteratePInvariantDerivationMulStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIteratePInvariantDerivationMul
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_bf.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIteratePInvariantDerivationMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.constantCoeff_iterate_p_invariantDerivation_mul : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → op μ (fun i => (X i : MvPowerSeries (Fin d) R)) (fun _ => 0) = (fun i => X i) → ∀ (u : Fin d → R) (F G : MvPowerSeries (Fin d) R), constantCoeff F = 0 → constantCoeff G = 0 → ∃ r : R, constantCoeff ((invDer μ u)^[p] (F * G)) = p * r := by sorry
