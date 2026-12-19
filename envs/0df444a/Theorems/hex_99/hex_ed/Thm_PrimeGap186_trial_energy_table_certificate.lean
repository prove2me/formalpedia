-- Prove2me | Theorems.hex_99.hex_ed.Thm_PrimeGap186_trial_energy_table_certificate
-- name    : PrimeGap186.trial_energy_table_certificate
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:17:43.117347+00:00
-- url     : https://prove2.me/theorems/99ed0cf2-3720-5941-879a-3efa3471dec5
-- title:
--   Three one-dimensional mass tables for the unnormalized energy bounds
-- statement:
--   Find nonnegative lower and upper enclosures for the three one-coordinate mass tables whose finite squared-amplitude sums certify both energy thresholds after cross multiplication. Below each cutoff the table uses the ordinary cell mass.
-- source:
--   Supporting result for PrimeGap186.physical_integral_bounds, https://prove2.me/theorems/4187f948-b23f-5b0e-9fb9-3b01992de6c7. Uses the trial definitions from OpenAI/PrimeGaps186 as adapted in PrimeGaps186Defs.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem trial_energy_table_certificate :
    let W := fun (k : ℕ) (j : Fin 98264) =>
      if j.val < k then (trialPhysicalMeasure {x | trialCellIndex x = j.val}).toReal else
      (trialPhysicalMeasure {x : FiniteMeasure ℝ | trialCellIndex x = j.val ∧
        (x : Measure ℝ) (Set.Ioi ((k : ℝ) * (trialMesh : ℝ))) = 0}).toReal
    let r := fun j : Fin 40 → Fin 98264 => ∑ i, (j i).val
    let K := fun t : ℕ => if t ≤ 89196 then 68225 else if t ≤ 95598 then 49152 else 46580
    let H := fun j : Fin 40 → Fin 98264 =>
      (∏ i : Fin 40, (trialProfileValue (j i).val : ℝ)) *
        ∑ s : Fin 11,
          (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
            (((r j : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10) *
          angularMonomial (trialAngularSignature s) (fun i => (trialCellMidpoint (j i).val : ℝ))
    let F := fun w : ℕ → Fin 98264 → ℝ =>
      (∑ j : Fin 40 → Fin 98264 with r j ≤ 98263,
        (∏ i, w (K (r j)) (j i)) * (H j)^2)
    ∃ L U : ℕ → Fin 98264 → ℝ,
      (∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ j,
         0 ≤ L k j ∧ L k j ≤ W k j ∧ W k j ≤ U k j) ∧
      (23685317816 : ℝ) / (10 : ℝ) ^ 24 * trialPhysicalNormalizer ≤ F L ∧
      F U ≤ (23685317890 : ℝ) / (10 : ℝ) ^ 24 * trialPhysicalNormalizer := by sorry

end PrimeGap186
