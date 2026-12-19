-- Prove2me | Theorems.hex_6c.hex_dd.Thm_PrimeGap186_trial_signed_energy_enclosure
-- name    : PrimeGap186.trial_signed_energy_enclosure
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:54:05.245047+00:00
-- url     : https://prove2.me/theorems/6cdda15f-a068-5258-87e5-0ee65f76ac62
-- title:
--   Signed integer enclosure of the grouped prime gap energy
-- statement:
--   Suppose integer intervals enclose the scaled angular moments and the grouped radial coefficients have a common integer denominator. Choosing the endpoint by the sign of each grouped coefficient bounds the quadratic energy after restoring the coordinate scale. The moment input may vary with the radius.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_signed_energy_enclosure (N k d S D : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (a : ℕ → Fin N → ℝ) (t : Fin N → ℝ) (c : ℕ → Fin k → ℝ)
    (sig : Fin k → Multiset ℕ) (q : ℕ → Multiset ℕ → ℤ)
    (L U : ℕ → Multiset ℕ → ℕ) :
    let M := fun (a : Fin N → ℝ) n => Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin N with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * m (r - j.val) p.2)).sum) n
    let f := fun p : Fin k × Fin k => sig p.1 + sig p.2
    let F := Finset.univ.image f
    let G := ∑ r ∈ Finset.range N, ∑ b, ∑ e,
      c r b * c r e * M (fun j => z * a r j) d r (sig b + sig e)
    let low := ∑ r ∈ Finset.range N, ∑ s ∈ F,
      q r s * ((if 0 ≤ q r s then L r s else U r s):ℤ)
    let high := ∑ r ∈ Finset.range N, ∑ s ∈ F,
      q r s * ((if 0 ≤ q r s then U r s else L r s):ℤ)
    (∀ r < N, ∀ s ∈ F, (q r s:ℝ) = D *
      ∑ p : Fin k × Fin k with f p = s, c r p.1 * c r p.2) →
    (∀ r < N, ∀ s ∈ F, (L r s:ℝ) ≤ S*M (a r) d r s ∧
      (S:ℝ)*M (a r) d r s ≤ U r s) →
    z^d * low ≤ (D:ℝ)*S*G ∧ (D:ℝ)*S*G ≤ z^d * high := by sorry

end PrimeGap186
