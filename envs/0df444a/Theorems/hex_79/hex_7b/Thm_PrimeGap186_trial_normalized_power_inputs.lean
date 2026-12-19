-- Prove2me | Theorems.hex_79.hex_7b.Thm_PrimeGap186_trial_normalized_power_inputs
-- name    : PrimeGap186.trial_normalized_power_inputs
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:52:38.103091+00:00
-- url     : https://prove2.me/theorems/797b9db9-fa5f-5c0e-8224-7f6758efffb4
-- title:
--   Outward rounding of normalized profile powers for prime gap 186
-- statement:
--   On the 98,264-cell trial grid the integer profile normalizer has a positive lower bound. For any enclosed nonnegative cell integers at scale 2^64, the explicit integer quotients at scale 2^176 enclose every normalized cell weight times every natural power of the midpoint.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_normalized_power_inputs (l w u : Fin 98264 → ℕ) (hw : ∀ j, l j ≤ w j ∧ w j ≤ u j) :
    let S : ℕ := 2^176
    let d : ℕ := 2*(2624989*98304)
    let T := fun j : ℕ => (2*j+1)*2742997
    let X := fun j => 100*d + T j
    let Y := fun j => 5*d + 907*T j
    let P := fun j => (21*100*d*Y j + 179*5*d*X j)^2
    let Q := fun j => (200*X j*Y j)^2
    let L := ∑ j ∈ Finset.range 98264, S*P j / Q j
    let U := ∑ j ∈ Finset.range 98264, (S*P j + Q j - 1) / Q j
    let A := fun (v : Fin 98264 → ℕ) (j : Fin 98264) (e : ℕ) =>
      P j.val * v j * 2^288 * T j.val ^ e
    let B := fun (j : Fin 98264) (e : ℕ) => Q j.val * d^e
    let a := fun j : Fin 98264 =>
      ((w j : ℝ) / 2^64) * (trialProfileValue j.val : ℝ)^2 / (trialProfileNormalizer : ℝ)
    let t := fun j : Fin 98264 => (trialCellMidpoint j.val : ℝ)
    0 < L ∧ (L:ℝ) ≤ S*(trialProfileNormalizer : ℝ) ∧
    (S:ℝ)*(trialProfileNormalizer : ℝ) ≤ U ∧
    ∀ j e, ((A l j e / (B j e * U) : ℕ):ℝ) ≤ S*(a j * t j ^ e) ∧
      (S:ℝ)*(a j * t j ^ e) ≤ (((A u j e + B j e * L - 1) / (B j e * L) : ℕ):ℝ) := by sorry

end PrimeGap186
