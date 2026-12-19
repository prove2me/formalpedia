-- Prove2me | Theorems.hex_88.hex_f1.Thm_PrimeGap186_trialJLambdaH_signed_lower_enclosure
-- name    : PrimeGap186.trialJLambdaH_signed_lower_enclosure
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:10:21.526485+00:00
-- url     : https://prove2.me/theorems/88f16e56-79a1-5c77-9036-f7ad72bf8eb1
-- title:
--   A lower enclosure for the signed marginal functional from cell-mass intervals
-- statement:
--   Given nonnegative lower and upper tables for the one-coordinate cell masses, approximate each marginal using lower weights and bound its absolute error by the sum of interval widths times absolute step values. The base and enlargement contributions use lower bounds on squared magnitudes and lower weights. The negatively weighted tail uses upper bounds on squared magnitudes and upper weights. The resulting finite expression is a lower bound for $J_{\lambda,H}$.
-- source:
--   Supporting result for PrimeGap186.physical_integral_bounds, https://prove2.me/theorems/4187f948-b23f-5b0e-9fb9-3b01992de6c7. Uses the trial definitions from OpenAI/PrimeGaps186 as adapted in PrimeGaps186Defs.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem trialJLambdaH_signed_lower_enclosure :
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
    let B := mask 39 89524 (fun r => if r ≤ 84930 then 0 else if r ≤ 87194 then 3 else 4)
    let E := mask 39 89914 (fun r => if r ≤ 85161 then 0 else if r ≤ 87249 then 5 else 6)
    let T := mask 39 98263 (fun _ => 0)
    ∀ l u : Cell → ℝ, (∀ b, 0 ≤ l b ∧ l b ≤ w b ∧ w b ≤ u b) →
      let m := fun (i : Fin 40) (y : Fin 39 → Cell) =>
        ∑ b : Cell, l b * H (i.insertNth b y)
      let err := fun (i : Fin 40) (y : Fin 39 → Cell) =>
        ∑ b : Cell, (u b - l b) * |H (i.insertNth b y)|
      let lo := fun i y => max 0 (|m i y| - err i y)
      let hi := fun i y => |m i y| + err i y
      let F := fun (v : Cell → ℝ) (f : Fin 40 → (Fin 39 → Cell) → ℝ)
          (mask' : (Fin 39 → Cell) → ℝ) =>
        (∑ i : Fin 40, ∑ y : Fin 39 → Cell, (∏ j, v (y j)) * (mask' y * f i y ^ 2)) /
          trialPhysicalNormalizer
      F l lo B + ((2479900401 / 2500000000 : ℝ) + (-843183 / 1000000000 : ℝ)) *
        F l lo (fun y => E y * (1 - B y)) +
        (-843183 / 1000000000 : ℝ) * F u hi (fun y => T y * (1 - E y)) ≤ trialJLambdaH := by sorry

end PrimeGap186
