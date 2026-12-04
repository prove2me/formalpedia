-- Prove2me | Theorems.hex_da.hex_aa.Thm_GlobalTheory_DPSeries_pow_eq_factorial_mul
-- name    : GlobalTheory.DPSeries.pow_eq_factorial_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:26:16.877338+00:00
-- url     : https://prove2.me/theorems/daaa7ce4-08d3-5034-af13-0a73b9d398e4
-- title:
--   DPSeries: pow eq factorial mul
-- statement:
--   The DPSeries construction uses the pow eq factorial mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesCoeffsInIdealPowEqFactorialMul.lean#L143-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesCoeffsInIdealPowEqFactorialMul.lean#L143-L164

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesCoeffsInIdealPowEqFactorialMul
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
open GlobalTheory GlobalTheory.DPSeries

theorem GlobalTheory.DPSeries.pow_eq_factorial_mul : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q]
    [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ J : Ideal B,
    (∀ x ∈ J, ∃ y ∈ J, x ^ p = p * y) → ∀ (τ : Type) (w : MvPowerSeries τ B),
    (∀ α, coeff α w ∈ J) → ∀ n : ℕ, 0 < n → ∃ y : MvPowerSeries τ B,
    (∀ α, coeff α y ∈ J) ∧ w ^ n = (n.factorial : MvPowerSeries τ B) * y := by sorry
