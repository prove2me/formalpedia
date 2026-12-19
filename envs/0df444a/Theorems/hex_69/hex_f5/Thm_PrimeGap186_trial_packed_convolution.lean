-- Prove2me | Theorems.hex_69.hex_f5.Thm_PrimeGap186_trial_packed_convolution
-- name    : PrimeGap186.trial_packed_convolution
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:54:52.775673+00:00
-- url     : https://prove2.me/theorems/69f5f242-a7bf-53f3-86d2-9ef0d0be8fbd
-- title:
--   Exact weighted convolution by packed integer multiplication
-- statement:
--   Pack each nonnegative integer row as a base B numeral. If the total weighted mass is below B, every retained digit of the weighted sum of packed products equals the corresponding ordinary convolution coefficient. This applies to the independent base 2^448 replay of the energy calculation.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_packed_convolution (N m r B : ℕ) (hr : r < N) (w : Fin m → ℕ) (a b : Fin m → ℕ → ℕ) :
    let mass := ∑ e, w e * (∑ i ∈ Finset.range N, a e i) * (∑ j ∈ Finset.range N, b e j)
    let pack := fun v : ℕ → ℕ => ∑ i ∈ Finset.range N, v i * B^i
    mass < B →
    (∑ e, w e * pack (a e) * pack (b e)) / B^r % B =
      ∑ e, w e * ∑ i ∈ Finset.range (r+1), a e i * b e (r-i) := by sorry

end PrimeGap186
