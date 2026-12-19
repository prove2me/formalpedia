-- Prove2me | Theorems.hex_a5.hex_91.Thm_PrimeGap186_trial_radix_two_weighted_convolution
-- name    : PrimeGap186.trial_radix_two_weighted_convolution
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:18:45.030781+00:00
-- url     : https://prove2.me/theorems/a591e4d8-9f19-5908-9f5b-001dacae0cd5
-- title:
--   Exact weighted convolution by forward and inverse radix-two recursion
-- statement:
--   Pad each input row with zeros, apply the radix-two forward transform, sum weighted pointwise products, then apply the reverse recursion with the inverse root and scale by the inverse length. Every retained output equals the ordinary weighted convolution when the transform length is at least twice the input length.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_radix_two_weighted_convolution {R : Type} [CommRing R] (n N m r : ℕ) (x y u : R)
    (hx : x^(2^n : ℕ) = -1) (hy : x*y = 1)
    (hu : u * ((2*2^n : ℕ):R) = 1) (hN : 2*N ≤ 2*2^n) (hr : r < N)
    (w : Fin m → R) (a b : Fin m → ℕ → R) :
    let fw : ℕ → R → (ℕ → R) → ℕ → R :=
      Nat.rec (motive := fun _ => R → (ℕ → R) → ℕ → R) (fun _ a _ => a 0)
        (fun n recu x a i => if i < 2^n then
          recu (x^2) (fun j => a j + a (2^n+j)) i else
          recu (x^2) (fun j => (a j - a (2^n+j))*x^j) (i-2^n))
    let bw : ℕ → R → (ℕ → R) → ℕ → R :=
      Nat.rec (motive := fun _ => R → (ℕ → R) → ℕ → R) (fun _ a _ => a 0)
        (fun n recu x a i =>
          let j := if i < 2^n then i else i-2^n
          let l := recu (x^2) a j
          let r := recu (x^2) (fun k => a (2^n+k)) j * x^j
          if i < 2^n then l+r else l-r)
    let pad := fun v : ℕ → R => fun j => if j < N then v j else 0
    let spec := fun i => ∑ e, w e * (fw (n+1) x (pad (a e)) i * fw (n+1) x (pad (b e)) i)
    u * bw (n+1) y spec r = ∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) := by sorry

end PrimeGap186
