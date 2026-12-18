-- Prove2me | Theorems.hex_8c.hex_c0.Thm_Prove2MeAndrasfai_weighted_bipartification
-- name    : Prove2MeAndrasfai.weighted_bipartification
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-01T21:27:33.701081+00:00
-- url     : https://prove2.me/theorems/8cc036e0-5c5f-5e46-a2be-e5b8e53b7a62
-- title:
--   The weighted one-twenty-fifth bound at every template rank
-- statement:
--   For every positive template rank and every finite simple graph mapping to that template, every nonnegative real vertex weight admits a two-coloring whose total product weight of monochromatic edges is at most the square of the total vertex weight divided by 25. [Original source](https://arxiv.org/pdf/0907.3928#page=7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/heinig-andrasfai-bipartification/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/heinig-andrasfai-bipartification/REVIEW.md)
-- source:
--   Peter Christian Heinig, The Erdős bipartification conjecture is true in the special case of Andrásfai graphs, Conjecture 6, p. 7 (2009), https://arxiv.org/pdf/0907.3928#page=7

import Definitions.hex_bf.hex_15.Def_Prove2MeAndrasfai

open Prove2MeAndrasfai

open scoped BigOperators

theorem Prove2MeAndrasfai.weighted_bipartification {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 0 < k) (f : V → Fin (3*k-1))
    (hf : ∀ ⦃u v⦄, G.Adj u v → templateAdj k (f u) (f v))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ color : V → Bool, (monochromaticWeight G w color) ≤ (∑ v, w v)^2 / 25 := by sorry
