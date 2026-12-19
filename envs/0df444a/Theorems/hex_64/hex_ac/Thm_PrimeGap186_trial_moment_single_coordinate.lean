-- Prove2me | Theorems.hex_64.hex_ac.Thm_PrimeGap186_trial_moment_single_coordinate
-- name    : PrimeGap186.trial_moment_single_coordinate
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:11:25.695576+00:00
-- url     : https://prove2.me/theorems/64ac8614-4d5f-54f3-bfdd-dba3383903d4
-- title:
--   One-coordinate initialization of the angular moment calculation
-- statement:
--   For a single coordinate the angular moment at radius r equals the weight of cell r times its midpoint value raised to the sum of all exponents, including repeated exponents and the empty signature.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_moment_single_coordinate (N : ℕ) (a t : Fin N → ℝ) (r : Fin N) (s : Multiset ℕ) :
    let M := fun n => Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin N with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * m (r - j.val) p.2)).sum) n
    M 1 r.val s = a r * t r ^ s.sum := by sorry

end PrimeGap186
