-- Prove2me | Theorems.hex_b2.hex_f4.Thm_GlobalTheory_FilCoeff_d_mul_x_one_mem_span_pow
-- name    : GlobalTheory.FilCoeff.d_mul_x_one_mem_span_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:34:56.267177+00:00
-- url     : https://prove2.me/theorems/b2f4a8fc-e9fc-554a-97ab-07f3431bae11
-- title:
--   Fil Coeff: d mul x one mem span pow
-- statement:
--   The Fil Coeff construction uses the d mul x one mem span pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedDifferenceIdealPowerMem.lean#L105-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedDifferenceIdealPowerMem.lean#L105-L132

import Mathlib
import Definitions.hex_60.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfEvalNatCastAdd
import Definitions.hex_11.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedDifferenceIdealPowerMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FilCoeff

theorem GlobalTheory.FilCoeff.d_mul_x_one_mem_span_pow :
    ∀ (B : Type) [CommRing B], (∀ n : ℕ, n ≠ 0 → IsUnit (n : B)) → ∀ (d q u : B), IsUnit u →
      q - 1 = d * u → ∀ (s : ℕ) (x : ℕ → B),
      (∀ k : ℕ, ∑ i ∈ Finset.range s, (q ^ k - 1) ^ i * Ring.inverse (i.factorial : B) * x i
        ∈ Ideal.span {d ^ s}) → d * x 1 ∈ Ideal.span {d ^ s} := by sorry
