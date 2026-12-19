-- Prove2me | Theorems.hex_d7.hex_73.Thm_PrimeGap186_trial_integer_difference_stream
-- name    : PrimeGap186.trial_integer_difference_stream
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:43:20.851465+00:00
-- url     : https://prove2.me/theorems/d773ddd0-cc84-5535-8cef-642343dc8fbb
-- title:
--   Integer forward differences for the prime gap 186 cell floors
-- statement:
--   Given d+1 exact scaled integer samples of a rational polynomial of degree at most d, a fixed row of d forward differences produces the scaled floor of every subsequent unit increment by additions and one integer division per output. The scale is 2^n and the common denominator is positive.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set
open Polynomial

namespace PrimeGap186

theorem trial_integer_difference_stream (F : ℚ[X]) (a d D n : ℕ) (y : ℕ → ℤ)
    (hd : F.natDegree ≤ d) (hD : 0 < D)
    (hy : ∀ i ≤ d, (y i : ℚ) = D * (2:ℚ)^n * F.eval ((a:ℚ)+i)) :
    let v := fun i : ℕ => if i < d then (fwdDiff (1:ℕ))^[i+1] y 0 else (0:ℤ)
    let step := fun z : ℕ → ℤ => fun i => if i < d then z i + z (i+1) else 0
    ∀ j : ℕ, (step^[j] v) 0 / (D:ℤ) =
      ⌊(2:ℚ)^n * (F.eval ((a:ℚ)+j+1) - F.eval ((a:ℚ)+j))⌋ := by sorry

end PrimeGap186
