-- Prove2me | Theorems.hex_cd.hex_a5.Thm_Prove2MeDArcaisDistinctZeros_prime_scaled_limit
-- name    : Prove2MeDArcaisDistinctZeros.prime_scaled_limit
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:24:57.223614+00:00
-- url     : https://prove2.me/theorems/cda57d91-37ac-5ef4-a892-522f6209dd19
-- title:
--   A single scaled limit along a fixed multiple of prime indices
-- statement:
--   There are M>0, a complex number z with positive real part, and a choice w(p) such that for all sufficiently large primes p, w(p) is a zero at index Mp, and Mp times w(p) tends to z along the primes. [Original source](https://arxiv.org/html/2608.18842v2#S4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/darcais-distinct-right-half-plane-zeros/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/darcais-distinct-right-half-plane-zeros/AUDIT.md)
-- source:
--   Charlton, Heim, Neuhauser, Stumpenhusen and Tröger, A Positive Proportion of the Reduced D’Arcais Polynomials is not Hurwitz, §4, https://arxiv.org/html/2608.18842v2#S4

import Definitions.hex_95.hex_8f.Def_Prove2MeDArcaisDistinctZeros

open Prove2MeDArcaisDistinctZeros

open scoped BigOperators

theorem Prove2MeDArcaisDistinctZeros.prime_scaled_limit :
    ∃ M : ℕ, 0 < M ∧ ∃ z : ℂ, 0 < z.re ∧ ∃ w : ℕ → ℂ,
      (∃ P : ℕ, ∀ p ≥ P, p.Prime → value (w p) (M*p)=0) ∧
      Filter.Tendsto (fun p : ℕ => ((M*p : ℕ) : ℂ)*w p)
        (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds z) := by sorry
