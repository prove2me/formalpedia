-- Prove2me | Theorems.hex_5c.hex_b2.Thm_Prove2MeStableDominationThreshold_subcubic_barrier
-- name    : Prove2MeStableDominationThreshold.subcubic_barrier
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:25:18.927807+00:00
-- url     : https://prove2.me/theorems/5cb2f540-5d8b-552f-b2e4-26ff502e11c6
-- title:
--   Linear recourse at a fixed tolerance on bipartite subcubic inputs
-- statement:
--   Some positive ε and c work for every deterministic strategy attaining ratio 1+ε on all bipartite degree-three inputs. For every size threshold it has a bipartite subcubic arrival at a prefix beyond that threshold with membership changes at least c times the current number of vertices. [Original source](https://arxiv.org/html/2412.13358v1#S5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/de-berg-sadhukhan-spieksma-stable-domination-threshold/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/de-berg-sadhukhan-spieksma-stable-domination-threshold/REVIEW.md)
-- source:
--   de Berg, Sadhukhan and Spieksma, concluding remarks on domination at fixed maximum degree, https://arxiv.org/html/2412.13358v1#S5

import Definitions.hex_0f.hex_57.Def_Prove2MeStableDominationThreshold

open Prove2MeStableDominationThreshold

open scoped BigOperators

theorem Prove2MeStableDominationThreshold.subcubic_barrier :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ S : Strategy,
      (∀ n (G : SimpleGraph (Fin n)), BoundedDegree G 3 → G.IsBipartite →
        Dominates G (S n G) ∧ ((S n G).card : ℝ) ≤ (1+ε)*optimum G) →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n+1 ∧ ∃ G : SimpleGraph (Fin (n+1)),
        BoundedDegree G 3 ∧ G.IsBipartite ∧ c*((n+1 : ℕ) : ℝ) ≤ (recourse S G : ℝ) := by sorry
