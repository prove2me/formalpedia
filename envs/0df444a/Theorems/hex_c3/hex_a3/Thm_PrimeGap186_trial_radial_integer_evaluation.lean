-- Prove2me | Theorems.hex_c3.hex_a3.Thm_PrimeGap186_trial_radial_integer_evaluation
-- name    : PrimeGap186.trial_radial_integer_evaluation
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:46:20.446149+00:00
-- url     : https://prove2.me/theorems/c3a34db6-1f40-5abd-8cbe-60fe94ed6f19
-- title:
--   Exact integer evaluation of the eleven radial polynomials
-- statement:
--   For every natural radius and trial signature the scaled radial polynomial evaluation equals an integer polynomial of degree at most six at the shifted mesh numerator. Each integer coefficient absorbs the complementary power of the mesh denominator.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_radial_integer_evaluation (r : ℕ) (b : Fin 11) :
    let D : ℤ := 10*2624989*98304
    let x : ℤ := 10*((r:ℤ)+20)*2742997-9*(2624989*98304)
    let w := fun i : Fin 7 => trialCoefficientInteger b i * D^(6-i.val)
    ((∑ i : Fin 7, w i * x^i.val : ℤ) : ℝ) =
      (10:ℝ)^10 * (D:ℝ)^6 * (trialRadialPolynomial b).eval₂ (Rat.castHom ℝ)
        (((r:ℝ)+20)*(trialMesh:ℝ)-9/10) := by sorry

end PrimeGap186
