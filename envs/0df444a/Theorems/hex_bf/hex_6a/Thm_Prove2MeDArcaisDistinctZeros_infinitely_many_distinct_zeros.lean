-- Prove2me | Theorems.hex_bf.hex_6a.Thm_Prove2MeDArcaisDistinctZeros_infinitely_many_distinct_zeros
-- name    : Prove2MeDArcaisDistinctZeros.infinitely_many_distinct_zeros
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:23:03.660356+00:00
-- url     : https://prove2.me/theorems/bf6a0799-a47a-5a6c-a211-f0eabc221aab
-- title:
--   Infinitely many distinct values in the right half-plane
-- statement:
--   The set of complex numbers in the open right half-plane that are zeros of at least one positive-index D’Arcais polynomial is infinite. [Original source](https://arxiv.org/html/2608.18842v2#S4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/darcais-distinct-right-half-plane-zeros/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/darcais-distinct-right-half-plane-zeros/AUDIT.md)
-- source:
--   Charlton, Heim, Neuhauser, Stumpenhusen and Tröger, A Positive Proportion of the Reduced D’Arcais Polynomials is not Hurwitz, §4, https://arxiv.org/html/2608.18842v2#S4

import Definitions.hex_95.hex_8f.Def_Prove2MeDArcaisDistinctZeros

open Prove2MeDArcaisDistinctZeros

open scoped BigOperators

theorem Prove2MeDArcaisDistinctZeros.infinitely_many_distinct_zeros :
    {w : ℂ | 0 < w.re ∧ ∃ n : ℕ, 0<n ∧ value w n=0}.Infinite := by sorry
