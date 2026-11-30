-- Prove2me | Theorems.hex_87.hex_3a.Thm_GRH_signed_balanced_moebius_square_sieve_with_growing_cutoff
-- name    : GRH.signed_balanced_moebius_square_sieve_with_growing_cutoff
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:39:34.259971+00:00
-- url     : https://prove2.me/theorems/873a06c8-6edc-4a6c-bdd1-2a912212d1cd
-- title:
--   Removing a growing set of prime squares at the required exponent
-- statement:
--   For a list of j primes, inclusion and exclusion controls the sifted divisor-box error by 2^j V². For a dilation prime p congruent to 1 modulo q, the removed pairs still cancel after restricting to the integers having a squared prime factor from the list. The change of centered signed remainder is at most (1+2^j)V². At N=u² and V=floor(sqrt(u)), all primes through 1+floor(log₂(u²+1)/(k+3)) can be used, with error at most 2(u²+1)^(1/2+1/(k+3)). The cutoff eventually exceeds every fixed bound and the original cofinal upper estimate is equivalent to the one on this smaller support.
-- source:
--   Original finite divisor-counting proof for the Prove2Me centered Möbius progression route. Earlier balanced-coefficient identity by this project: https://prove2.me/theorems/4c9e7ca9-e5ba-49f1-a5f9-cd528cd6d115 .

import Definitions.hex_06.hex_d1.Def_GRH_SquareDivisorSieve
open Finset GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.SquareDivisorSieve GRH.FactorialMoebius

theorem GRH.signed_balanced_moebius_square_sieve_with_growing_cutoff :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ N V : ℕ,
      ∀ P : List ℕ, (∀ r ∈ P, r.Prime) → ∀ D : ℕ, 0 < D →
      |siftBox a N V D P - siftMain q N V P D| ≤ (2 : ℝ) ^ P.length * (V : ℝ) ^ 2) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ p V N : ℕ, p.Prime → (p : ZMod q) = 1 →
      ∀ P : List ℕ, (∀ r ∈ P, r.Prime) → |retained q a p V N - siftRetained q a p V N P| ≤
        (1 + (2 : ℝ) ^ P.length) * (V : ℝ) ^ 2) ∧
    (∀ m r : ℕ, r ∈ primesThrough m ↔ r.Prime ∧ r ≤ m + 1) ∧
    (∀ k B : ℕ, ∃ U : ℕ, ∀ u ≥ U, B ≤ cutoff k u) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ p k u : ℕ, p.Prime → (p : ZMod q) = 1 →
      |retained q a p u.sqrt (u ^ 2) - siftRetained q a p u.sqrt (u ^ 2) (primesThrough (cutoff k u))| ≤
        2 * ((u : ℝ) ^ 2 + 1) ^ (exponent k)) ∧
    (cofinalRetained ↔ cofinalSifted) := by sorry
