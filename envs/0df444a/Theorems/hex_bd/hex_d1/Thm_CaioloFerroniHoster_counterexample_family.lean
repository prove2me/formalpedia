-- Prove2me | Theorems.hex_bd.hex_d1.Thm_CaioloFerroniHoster_counterexample_family
-- name    : CaioloFerroniHoster.counterexample_family
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-11-28T03:13:10.898369+00:00
-- url     : https://prove2.me/theorems/bdd1a9d2-6455-405b-99bc-8474e7805701
-- title:
--   Counterexample family for both dual Chow real-rootedness assertions
-- statement:
--   For every prime power $q$ with $q\ge17$, there are finite fields $F,K$ with $|F|=q$ and an extension structure of degree four. There is a simple rank-five matroid on the disjoint union of the projective points of $K\times K$ over $F$ and a copy of $K$, with the entire set as ground. Its degree-four dual Chow polynomial is everywhere positive on the real line. Its degree-five dual right augmented Chow polynomial has only the real root $-1$ and that root is simple. Neither polynomial splits over the reals. See the [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/caiolo-ferroni-hoster/PROOF.md).
-- source:
--   Caiolo–Ferroni–Hoster, Conjecture 7.3 and its accompanying augmented assertion, https://arxiv.org/html/2605.28474v1#S7.SS2. The stronger family is from https://github.com/1337isnot1337/solved-conjectures/tree/4207a936b7bc1b722ad3f8d1b0fa090e8763b048/results/caiolo-ferroni-hoster.

import Definitions.hex_9a.hex_3d.Def_CaioloFerroniHosterRankFive
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits

open CaioloFerroniHoster Polynomial
open scoped Classical

theorem CaioloFerroniHoster.counterexample_family (q : ℕ) (hprime : IsPrimePow q) (hq : 17 ≤ q) :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K), Fintype.card F = q ∧ Module.finrank F K = 4 ∧
      ∃ M : Matroid (Point F (K × K) K),
        M.E = Set.univ ∧ IsSimple M ∧ M.eRank = 5 ∧
        (matroidDualChow M).natDegree = 4 ∧
        (∀ x : ℝ, 0 < (matroidDualChow M).eval x) ∧
        (matroidDualAugmented M).natDegree = 5 ∧
        (∀ x : ℝ, (matroidDualAugmented M).eval x = 0 ↔ x = -1) ∧
        (matroidDualAugmented M).derivative.eval (-1) ≠ 0 ∧
        ¬ (matroidDualChow M).Splits ∧ ¬ (matroidDualAugmented M).Splits := by sorry
