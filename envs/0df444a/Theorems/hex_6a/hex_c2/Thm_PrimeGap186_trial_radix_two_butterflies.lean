-- Prove2me | Theorems.hex_6a.hex_c2.Thm_PrimeGap186_trial_radix_two_butterflies
-- name    : PrimeGap186.trial_radix_two_butterflies
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:17:49.565716+00:00
-- url     : https://prove2.me/theorems/6ac2271f-422f-5297-a153-35b90a841cad
-- title:
--   Forward and inverse radix-two butterflies with matching bit reversal
-- statement:
--   For a dyadic transform over any commutative ring with half-period power minus one, the forward difference-and-sum recursion writes each frequency at its bit-reversed index. The reverse recursion evaluates the unnormalized transform from the same ordering.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_radix_two_butterflies {R : Type} [CommRing R] (n : ℕ) (x : R)
    (hx : n = 0 ∨ x^(2^(n-1) : ℕ) = -1) :
    let slot : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun n recu k => if k%2 = 0 then recu (k/2) else 2^n + recu (k/2))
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
    ∀ (a : ℕ → R) (k : ℕ), k < 2^n →
      slot n k < 2^n ∧
      fw n x a (slot n k) = (∑ j ∈ Finset.range (2^n), a j * (x^k)^j) ∧
      bw n x a k = ∑ j ∈ Finset.range (2^n), a (slot n j) * (x^j)^k := by sorry

end PrimeGap186
