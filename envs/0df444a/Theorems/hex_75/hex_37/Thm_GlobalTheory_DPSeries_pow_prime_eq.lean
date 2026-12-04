-- Prove2me | Theorems.hex_75.hex_37.Thm_GlobalTheory_DPSeries_pow_prime_eq
-- name    : GlobalTheory.DPSeries.pow_prime_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:40:37.362643+00:00
-- url     : https://prove2.me/theorems/7537c3c2-448d-5444-9b2f-74c0db2c6e1e
-- title:
--   DPSeries: pow prime eq
-- statement:
--   The DPSeries construction uses the pow prime eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesCoeffsInIdealPowEqFactorialMul.lean#L87-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesCoeffsInIdealPowEqFactorialMul.lean#L87-L110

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
variable {B : Type} [CommRing B] {τ : Type}
variable (p : ℕ) (J : Ideal B)
variable {p J}

theorem GlobalTheory.DPSeries.pow_prime_eq (hp : p.Prime) (hJ : ∀ x ∈ J, ∃ y ∈ J, x ^ p = p * y)
    {w : MvPowerSeries τ B} (hw : w ∈ coeffIdeal J τ) :
    ∃ y ∈ coeffIdeal J τ, w ^ p = (p : MvPowerSeries τ B) * y := by sorry
