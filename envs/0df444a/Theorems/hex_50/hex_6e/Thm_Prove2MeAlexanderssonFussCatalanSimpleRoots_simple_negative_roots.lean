-- Prove2me | Theorems.hex_50.hex_6e.Thm_Prove2MeAlexanderssonFussCatalanSimpleRoots_simple_negative_roots
-- name    : Prove2MeAlexanderssonFussCatalanSimpleRoots.simple_negative_roots
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:22:55.491909+00:00
-- url     : https://prove2.me/theorems/506e594c-4432-576f-9d6b-6524d55173d0
-- title:
--   The nonconstant enumerator has one simple zero and a prescribed number of simple negative zeros
-- statement:
--   For m,n≥1 and 1≤k<n, the enumerator is a positive scalar times X times a monic product of min(k−1,n−k−1) distinct negative linear factors. [Original source](https://www.symmetricfunctions.com/realRootedOpenProblems.htm) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-fuss-catalan/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-fuss-catalan/NOVELTY.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/FussRoots.lean)
-- source:
--   Per Alexandersson, refined Fuss–Catalan question and the later exact simple-root count, https://www.symmetricfunctions.com/realRootedOpenProblems.htm

import Definitions.hex_5b.hex_eb.Def_Prove2MeAlexanderssonFussCatalanSimpleRoots

open Prove2MeAlexanderssonFussCatalanSimpleRoots

open scoped BigOperators

theorem Prove2MeAlexanderssonFussCatalanSimpleRoots.simple_negative_roots (m n k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ c : ℝ, 0 < c ∧ ∃ r : Fin (min (k-1) (n-k-1)) → ℝ,
      StrictMono r ∧ (∀ i, r i < 0) ∧
      enumerator m n k=Polynomial.C c*Polynomial.X*(∏ i, (Polynomial.X-Polynomial.C (r i))) := by sorry
