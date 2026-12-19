-- Prove2me | Theorems.hex_97.hex_13.Thm_PrimeGap186_trial_rational_cell_floor
-- name    : PrimeGap186.trial_rational_cell_floor
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:31:44.044581+00:00
-- url     : https://prove2.me/theorems/97138016-c0bf-501b-ae7d-695bdc94a8b0
-- title:
--   Exact rational evaluation of geometric cell floors for prime gap 186
-- statement:
--   For arbitrary natural cap k, cell index j and truncation order n, the scaled floor of the nested geometric integral equals the scaled floor of a difference of two rational polynomial evaluations. The construction includes the second integral starting at twice the cap. Taking n = 64 gives the nonconstant cell inputs of the energy calculation.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set
open Polynomial

namespace PrimeGap186

theorem trial_rational_cell_floor (k j n : ℕ) :
    let R := fun t : ℝ => (∑ i ∈ Finset.range n, (1-t/(2*(k:ℝ)))^i) / (2*(k:ℝ))
    let P := fun t : ℝ => ∫ u in (k:ℝ)..t, R u
    let Q := fun t : ℝ => ∫ u in 2*(k:ℝ)..t, P (u-k) * R u
    let a := ∫ x in (j:ℝ)..(j:ℝ)+1,
        1 - P x + if 2*k ≤ j then Q x else 0
    let I := fun p : ℚ[X] => ∑ i ∈ p.support,
      monomial (i+1) (p.coeff i / ((i:ℚ)+1))
    let J := fun (p : ℚ[X]) (b : ℚ) => I p - C ((I p).eval b)
    let w := (2*(k:ℚ))⁻¹
    let r := (∑ i ∈ Finset.range n, (1-X*C w)^i) * C w
    let p := J r k
    let q := J (p.comp (X-C (k:ℚ)) * r) (2*k)
    let F := I (1 - p + if 2*k ≤ j then q else 0)
    ⌊(2:ℝ)^n * a⌋ = ⌊(2:ℚ)^n * (F.eval ((j:ℚ)+1) - F.eval (j:ℚ))⌋ := by sorry

end PrimeGap186
