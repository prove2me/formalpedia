-- Prove2me | Theorems.hex_b5.hex_9e.Thm_GRH_sifted_outer_semiprime_coefficients_and_exact_signed_selection
-- name    : GRH.sifted_outer_semiprime_coefficients_and_exact_signed_selection
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T23:20:45.592987+00:00
-- url     : https://prove2.me/theorems/b59e4697-3a30-5a45-a28a-a6171770d70e
-- title:
--   Signed outer semiprime coefficients and exact selection in a sifted Möbius sum
-- statement:
--   For any squarefree positive core b at most V, and two distinct primes r,s above V, the upper-interval product b*r*s in the selected class survives the dilation and every prime-square sieve and has coefficient 2μ(b), provided p does not divide b and N/p < b*r*s ≤ N. In the same sifted sum, a set of nonnegative total integer weight m can be deleted with exactly floor(m/2) disjoint terms of weight −2 whenever that many are available. The difference between the two centered sums is exactly m mod 2.
-- source:
--   An original finite step for the uniform GRH mission, on the open sifted estimate https://prove2.me/theorems/a5d120dc-ba91-533e-8098-23d9b4452a3b .

import Definitions.hex_06.hex_d1.Def_GRH_SquareDivisorSieve
open Finset GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.SquareDivisorSieve
open scoped Classical

theorem GRH.sifted_outer_semiprime_coefficients_and_exact_signed_selection :
    (∀ {q : ℕ} (a : ZMod q) {p V N b r s : ℕ} (P : List ℕ),
      (∀ d ∈ P, Nat.Prime d) → p.Prime → p ≤ V → Squarefree b → 0 < b → b ≤ V → ¬p ∣ b →
      r.Prime → s.Prime → r ≠ s → V < r → V < s → N/p < b*(r*s) → b*(r*s) ≤ N →
      ((b*(r*s):ℕ):ZMod q)=a → b*(r*s) ∈ Ioc 0 N \ removed p V N ∧ sift P (b*(r*s)) ∧
      term a V (b*(r*s))=2*mu b) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (p V N : ℕ) (P : List ℕ) (S T : Finset ℕ) (m : ℕ),
      let A := Ioc 0 N \ removed p V N
      let w := fun n => if sift P n then term a V n else 0
      S ⊆ A → T ⊆ A → Disjoint S T → (∑ n ∈ S, w n) = (m:ℝ) →
      (∀ n ∈ T, w n = -2) → m/2 ≤ T.card → ∃ U ⊆ T, U.card=m/2 ∧
      siftRetained q a p V N P - ((∑ n ∈ A \ (S ∪ U), w n) -
        (mainTerm q N V V - rejectedMain q N V P)) = ((m%2:ℕ):ℝ)) := by sorry
