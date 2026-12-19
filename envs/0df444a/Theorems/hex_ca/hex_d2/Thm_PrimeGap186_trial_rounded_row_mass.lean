-- Prove2me | Theorems.hex_ca.hex_d2.Thm_PrimeGap186_trial_rounded_row_mass
-- name    : PrimeGap186.trial_rounded_row_mass
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:58:18.254794+00:00
-- url     : https://prove2.me/theorems/cad28af9-2e6c-53e3-9ef9-b714a3ad6cac
-- title:
--   Mass growth for truncated weighted convolution with outward rounding
-- statement:
--   For any list of weighted pairs of nonnegative natural rows and a positive scale S, suppose each retained output is at most the ceiling of its convolution coefficient divided by S. The sum of the first N outputs is at most the weighted input mass divided by S, rounded down, plus N. This covers both rounding directions.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_rounded_row_mass (N S : ℕ) (hs : 0 < S) (L : List (ℕ × ℕ × ℕ))
    (A : ℕ → ℕ → ℕ) (y : ℕ → ℕ) :
    let mass := fun k => ∑ i ∈ Finset.range N, A k i
    let B := (L.map (fun e => e.2.2 * mass e.1 * mass e.2.1)).sum
    let z := fun r => (L.map (fun e => e.2.2 *
      ∑ i ∈ Finset.range (r+1), A e.1 i * A e.2.1 (r-i))).sum
    (∀ r < N, y r ≤ (z r + S - 1)/S) →
    (∑ r ∈ Finset.range N, y r) ≤ B/S + N := by sorry

end PrimeGap186
