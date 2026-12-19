-- Prove2me | Theorems.hex_b6.hex_3b.Thm_PrimeGap186_trial_flat_weighted_convolution
-- name    : PrimeGap186.trial_flat_weighted_convolution
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:32:58.43471+00:00
-- url     : https://prove2.me/theorems/b63b2aa7-470e-5066-b222-5d7b2beb2a93
-- title:
--   Exact weighted convolution with flattened in-place radix-two stages
-- statement:
--   Over a commutative ring, take a dyadic transform length at least twice the input length, a root with half-length power minus one, and inverses for the root and length. With the corresponding power tables, descending pair updates on zero-padded rows, weighted pointwise products, ascending pair updates and scaling recover each retained convolution coefficient.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_flat_weighted_convolution {R : Type} [CommRing R] (n N m r : ℕ) (x y u : R)
    (hx : x^(2^n : ℕ) = -1) (hy : x*y = 1)
    (hu : u * ((2*2^n : ℕ):R) = 1) (hN : 2*N ≤ 2*2^n) (hr : r < N)
    (w : Fin m → R) (a b : Fin m → ℕ → R)
    (tw itw : ℕ → R) (ht : ∀ i < 2^(n+1), tw i = x^i)
    (hit : ∀ i < 2^(n+1), itw i = y^i) :
    let H := 2^(n+1)
    let stage := fun (d : ℕ) (op : ℕ → R → R → R × R) (a : ℕ → R) =>
      (List.range (H/2)).foldl (fun (z : ℕ → R) (k : ℕ) =>
        let p := 2*d*(k/d)+k%d
        let v := op (k%d) (z p) (z (p+d))
        fun i => if i = p then v.1 else if i = p+d then v.2 else z i) a
    let down : ℕ → (ℕ → R) → ℕ → R :=
      Nat.rec (motive := fun _ => (ℕ → R) → ℕ → R) (fun a => a)
        (fun n recu a => recu (stage (2^n)
          (fun j l r => (l+r,(l-r)*tw (j*(H/(2*2^n))))) a))
    let up : ℕ → (ℕ → R) → ℕ → R :=
      Nat.rec (motive := fun _ => (ℕ → R) → ℕ → R) (fun a => a)
        (fun n recu a => stage (2^n)
          (fun j l r => (l+r*itw (j*(H/(2*2^n))),l-r*itw (j*(H/(2*2^n))))) (recu a))
    let pad := fun v : ℕ → R => fun j => if j < N then v j else 0
    let spec := fun i => ∑ e, w e * (down (n+1) (pad (a e)) i * down (n+1) (pad (b e)) i)
    u * up (n+1) spec r = ∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) := by sorry

end PrimeGap186
