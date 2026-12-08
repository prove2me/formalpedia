-- Prove2me | Theorems.hex_7b.hex_42.Thm_Prove2MeUncountableTripleRainbow_prescribed_pair_collision
-- name    : Prove2MeUncountableTripleRainbow.prescribed_pair_collision
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:34:11.796244+00:00
-- url     : https://prove2.me/theorems/7b4276e1-abf9-5860-986b-7f02ce458957
-- title:
--   Uncountable triple coloring with collisions for every prescribed pair
-- statement:
--   There is a coloring of triples of the first uncountable ordinal by that ordinal with each fiber of size at most two. Given u<v and an uncountable set X above v, there are a<b in X for which the triples (u,a,b) and (v,a,b) get the same color. [Original source](https://arxiv.org/pdf/1809.00649#page=15) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/zhang-uncountable-triple-rainbow/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/zhang-uncountable-triple-rainbow/REVIEW.md)
-- source:
--   Jing Zhang, Some remarks on uncountable rainbow Ramsey theory, Question 5.5, https://arxiv.org/pdf/1809.00649#page=15

import Definitions.hex_59.hex_9a.Def_Prove2MeUncountableTripleRainbow

open Prove2MeUncountableTripleRainbow

open scoped BigOperators

theorem Prove2MeUncountableTripleRainbow.prescribed_pair_collision :
    ∃ f : Triple → OmegaOne,
      (∀ γ : OmegaOne, {p : Triple | f p = γ}.encard ≤ 2) ∧
      ∀ (u v : OmegaOne) (huv : u < v) (X : Set OmegaOne),
        ¬ X.Countable → ∀ (hTail : ∀ x ∈ X, v < x),
        ∃ (a b : OmegaOne) (ha : a ∈ X) (_hb : b ∈ X) (hab : a < b),
          f ⟨(u,a,b), lt_trans huv (hTail a ha), hab⟩ =
            f ⟨(v,a,b), (hTail a ha), hab⟩ := by sorry
