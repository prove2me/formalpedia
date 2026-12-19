-- Prove2me | Theorems.hex_c1.hex_c0.Thm_PrimeGap186_trial_geometric64_integer_stream
-- name    : PrimeGap186.trial_geometric64_integer_stream
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:45:21.453304+00:00
-- url     : https://prove2.me/theorems/c1c02745-6253-5e62-8d61-b1b3c11fe043
-- title:
--   Exact integer streams for the 64-term prime gap 186 cell integrals
-- statement:
--   Start at any natural cell b. Within the same piece of the geometric formula, the scaled integral floor at b+j equals the first entry of the j-th integer difference row divided by its common denominator. The starting row is defined entirely by rational polynomial samples. The low piece uses 66 samples and the high piece uses 130.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set
open Polynomial

namespace PrimeGap186

theorem trial_geometric64_integer_stream (k b : ℕ) :
    let I := fun p : ℚ[X] => ∑ i ∈ p.support,
      monomial (i+1) (p.coeff i / ((i:ℚ)+1))
    let J := fun (p : ℚ[X]) (a : ℚ) => I p - C ((I p).eval a)
    let w := (2*(k:ℚ))⁻¹
    let r := (∑ i ∈ Finset.range 64, (1-X*C w)^i) * C w
    let p := J r k
    let q := J (p.comp (X-C (k:ℚ)) * r) (2*k)
    let F := I (1 - p + if 2*k ≤ b then q else 0)
    let d := if 2*k ≤ b then 129 else 65
    let u := fun i : ℕ => (2:ℚ)^64 * F.eval ((b:ℚ)+i)
    let D := (Finset.range (d+1)).lcm (fun i => (u i).den)
    let y := fun i => ⌊(D:ℚ) * u i⌋
    let v := fun i : ℕ => if i < d then (fwdDiff (1:ℕ))^[i+1] y 0 else (0:ℤ)
    let step := fun z : ℕ → ℤ => fun i => if i < d then z i + z (i+1) else 0
    ∀ j : ℕ, (2*k ≤ b+j ↔ 2*k ≤ b) →
      let R := fun t : ℝ => (∑ i ∈ Finset.range 64, (1-t/(2*(k:ℝ)))^i) / (2*(k:ℝ))
      let P := fun t : ℝ => ∫ u in (k:ℝ)..t, R u
      let Q := fun t : ℝ => ∫ u in 2*(k:ℝ)..t, P (u-k) * R u
      let a := ∫ x in ((b+j:ℕ):ℝ)..((b+j:ℕ):ℝ)+1,
        1 - P x + if 2*k ≤ b+j then Q x else 0
      ⌊(2:ℝ)^64 * a⌋ = (step^[j] v) 0 / (D:ℤ) := by sorry

end PrimeGap186
