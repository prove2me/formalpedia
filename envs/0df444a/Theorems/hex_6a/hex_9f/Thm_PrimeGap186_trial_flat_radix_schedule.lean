-- Prove2me | Theorems.hex_6a.hex_9f.Thm_PrimeGap186_trial_flat_radix_schedule
-- name    : PrimeGap186.trial_flat_radix_schedule
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:31:23.896611+00:00
-- url     : https://prove2.me/theorems/6a9f18a2-ae38-5ac7-91c1-495681315f44
-- title:
--   Flattened forward and inverse butterfly schedules agree with recursion
-- statement:
--   For a length 2^n array over any commutative ring with a power table for x, the descending and ascending in-place stages give exactly the recursive forward and backward butterfly values on every valid index. The backward schedule takes its own power table, usually for the inverse root, without final scaling.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_flat_radix_schedule {R : Type} [CommRing R] (n : ℕ) (x : R) (tw : ℕ → R) (ht : ∀ i < 2^n, tw i = x^i) (a : ℕ → R) :
    let H := 2^n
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
          (fun j l r => (l+r*tw (j*(H/(2*2^n))),l-r*tw (j*(H/(2*2^n))))) (recu a))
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
    ∀ i < H, down n a i = fw n x a i ∧ up n a i = bw n x a i := by sorry

end PrimeGap186
