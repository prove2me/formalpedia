-- Prove2me | Theorems.hex_87.hex_0e.Thm_NullConeClock_two_smearing_gram_and_bracket
-- name    : NullConeClock.two_smearing_gram_and_bracket
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T02:18:13.690779+00:00
-- url     : https://prove2.me/theorems/870e2f32-f590-4a29-bf0f-ea2c30d81809
-- title:
--   Exact moments of the two null-clock smearing profiles
-- statement:
--   For the two trigonometric profiles in Baraiya’s radial cells, both means vanish. The diagonal Gram integrals on the unit interval are 5/32 and 1/16, the cross integral vanishes, and the derivative pairing is π/4. The first profile has derivative equal to 4π times the second.
-- source:
--   Vishal Singh Baraiya, zero-point focusing, Lemma 1 steps 1–3. These are the unweighted unit-interval integrals for the specified profiles. Passing to physical radial cells requires controlling the radial weights and applying the quadratic-form bound. https://doi.org/10.5281/zenodo.24577549

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Real intervalIntegral

theorem NullConeClock.two_smearing_gram_and_bracket :
    let u := fun x : ℝ => Real.sin (Real.pi*x)^2 * Real.sin (2*Real.pi*x)
    let v := fun x : ℝ => Real.sin (Real.pi*x)^2 * (Real.cos (2*Real.pi*x)+1/2)
    (∀ x, HasDerivAt u (4*Real.pi*v x) x) ∧
    (∫ x in (0:ℝ)..1, u x ^ 2) = 5/32 ∧
    (∫ x in (0:ℝ)..1, v x ^ 2) = 1/16 ∧
    (∫ x in (0:ℝ)..1, u x * v x) = 0 ∧
    (∫ x in (0:ℝ)..1, u x) = 0 ∧ (∫ x in (0:ℝ)..1, v x) = 0 ∧
    (∫ x in (0:ℝ)..1, deriv u x * v x) = Real.pi/4 := by sorry
