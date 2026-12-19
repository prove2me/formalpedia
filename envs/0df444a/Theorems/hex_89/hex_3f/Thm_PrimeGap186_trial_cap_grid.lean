-- Prove2me | Theorems.hex_89.hex_3f.Thm_PrimeGap186_trial_cap_grid
-- name    : PrimeGap186.trial_cap_grid
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:05:53.603246+00:00
-- url     : https://prove2.me/theorems/893f5b67-6387-59c1-a443-bedce76062ff
-- title:
--   Exact finite sums for both prime-gap cap functionals
-- statement:
--   The physical normalizer is positive. Encode each fragment measure by its mesh index clipped at 98264 and seven bits indicating zero mass above the seven relevant thresholds. With the actual one-coordinate masses of these cells as weights, the normalized squared step integral and signed sum of squared marginals equal the two finite formulas displayed in the statement. This reduces the three cap inequalities to finite weighted sums. Numerical bounds on the weights and sums remain to be verified.
-- source:
--   Supporting result for PrimeGap186.physical_integral_bounds, https://prove2.me/theorems/4187f948-b23f-5b0e-9fb9-3b01992de6c7. Uses the trial definitions from OpenAI/PrimeGaps186 as adapted in PrimeGaps186Defs.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem trial_cap_grid :
    let Cell := Fin 98265 × (Fin 7 → Bool)
    let L : Fin 7 → ℕ := ![68225, 49152, 46580, 44781, 35265, 44976, 35419]
    let q : FiniteMeasure ℝ → Cell := fun x =>
      (⟨min (trialCellIndex x) 98264, by omega⟩,
       fun k => decide ((x : Measure ℝ) (Set.Ioi ((L k : ℝ) * (trialMesh : ℝ))) = 0))
    let w : Cell → ℝ := fun b => (trialPhysicalMeasure {x | q x = b}).toReal
    let mask := fun (n N : ℕ) (k : ℕ → Fin 7) (x : Fin n → Cell) =>
      let r := ∑ i, (x i).1.val
      if r ≤ N ∧ ∀ i, (x i).2 (k r) = true then (1 : ℝ) else 0
    let H := fun x : Fin 40 → Cell =>
      let j := fun i => (x i).1.val
      mask 40 98263 (fun r => if r ≤ 89196 then 0 else if r ≤ 95598 then 1 else 2) x *
      ((∏ i : Fin 40, (trialProfileValue (j i) : ℝ)) *
        ∑ s : Fin 11,
          (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
            ((((∑ i, j i : ℕ) : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10) *
          angularMonomial (trialAngularSignature s) (fun i => (trialCellMidpoint (j i) : ℝ)))
    let M := fun (i : Fin 40) (y : Fin 39 → Cell) =>
      ∑ b : Cell, w b * H (i.insertNth b y)
    let J := fun m : (Fin 39 → Cell) → ℝ =>
      (∑ i : Fin 40, ∑ y : Fin 39 → Cell, (∏ j, w (y j)) * (m y * M i y ^ 2)) /
        trialPhysicalNormalizer
    let B := mask 39 89524 (fun r => if r ≤ 84930 then 0 else if r ≤ 87194 then 3 else 4)
    let E := mask 39 89914 (fun r => if r ≤ 85161 then 0 else if r ≤ 87249 then 5 else 6)
    let T := mask 39 98263 (fun _ => 0)
    0 < trialPhysicalNormalizer ∧
    trialIH = (∑ x : Fin 40 → Cell, (∏ i, w (x i)) * H x ^ 2) / trialPhysicalNormalizer ∧
    trialJLambdaH = J B +
      ((2479900401 / 2500000000 : ℝ) + (-843183 / 1000000000 : ℝ)) *
        J (fun y => E y * (1 - B y)) +
      (-843183 / 1000000000 : ℝ) * J (fun y => T y * (1 - E y)) := by sorry

end PrimeGap186
