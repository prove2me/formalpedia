-- Prove2me | Theorems.hex_49.hex_7b.Thm_FairCoreImputations_lemma_11
-- name    : FairCoreImputations.lemma_11
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:45:56.738997+00:00
-- url     : https://prove2.me/theorems/497b8462-bafe-5d49-b10c-3baee9006f6b
-- title:
--   Lemma 11 — restriction to a union of H0-components preserves maximum matchings, the classification and the core
-- statement:
--   Let $W$ be the vertex set of a set of components of $H_0$ and $H(W)$ the induced edge-weighted subgraph. (1) The projection onto $H(W)$ of a maximum weight matching of $G$ is a maximum weight matching of $H(W)$, and every maximum weight matching of $H(W)$ is such a projection. (2) Every vertex of $H(W)$, and every edge of $G$ inside $W$, is essential / viable / subpar in $H(W)$ exactly when it is so in $G$. (3) The projection of a core imputation of $G$ is a core imputation of $H(W)$.
--
--   Differences from the source:
--   - reading: S a set of unique imputation and fundamental components → W any set of vertices closed under H0-reachability; reason: every component of H0 is of one of the two kinds, so these are the same sets
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 11, p. 28 (PDF 29)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 11,
p. 28 (PDF 29): for a set `S` of components of `H₀` with vertex set `W = W_S` and the induced
edge-weighted subgraph `H(W)`:
1. the projection of a maximum weight matching of `G` onto `H(W)` is a maximum weight matching
   of `H(W)`, and every maximum weight matching of `H(W)` arises in this manner;
2. the projection of the partition of the vertices and edges of `G` into essential, viable and
   subpar is the partition for `H(W)`;
3. the projection of a core imputation of `G` onto `H(W)` is a core imputation for `H(W)`.

**Formalization Note.** `W` is any union of components of `H₀` (closed under `H₀`-reachability);
`H(W)` is the assignment game `restrictGame a W` on the agents of `W`. The projection of `P` is
the set `Q` of pairs of agents of `H(W)` whose underlying pair lies in `P`. Part 2 is stated for
every agent of `H(W)` and every pair of agents of `H(W)` that is an edge of `G`. -/
theorem lemma_11 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (W : Set (U ⊕ V)) [DecidablePred (· ∈ W)]
    (hW : ∀ x ∈ W, h0Component a x ⊆ W) :
    (∀ P, IsMaxWeightMatching a P →
      ∀ Q : Finset ({i : U // Sum.inl i ∈ W} × {j : V // Sum.inr j ∈ W}),
        (∀ e, e ∈ Q ↔ (e.1.1, e.2.1) ∈ P) → IsMaxWeightMatching (restrictGame a W) Q) ∧
    (∀ Q, IsMaxWeightMatching (restrictGame a W) Q →
      ∃ P, IsMaxWeightMatching a P ∧ ∀ e, e ∈ Q ↔ (e.1.1, e.2.1) ∈ P) ∧
    (∀ x, (IsEssential (restrictGame a W) x ↔ IsEssential a (liftAgent W x)) ∧
      (IsViable (restrictGame a W) x ↔ IsViable a (liftAgent W x)) ∧
      (IsSubpar (restrictGame a W) x ↔ IsSubpar a (liftAgent W x))) ∧
    (∀ e : {i : U // Sum.inl i ∈ W} × {j : V // Sum.inr j ∈ W}, (e.1.1, e.2.1) ∈ edges a →
      (IsEssentialEdge (restrictGame a W) e ↔ IsEssentialEdge a (e.1.1, e.2.1)) ∧
      (IsViableEdge (restrictGame a W) e ↔ IsViableEdge a (e.1.1, e.2.1)) ∧
      (IsSubparEdge (restrictGame a W) e ↔ IsSubparEdge a (e.1.1, e.2.1))) ∧
    (∀ p ∈ core a, restrictPayoff p W ∈ core (restrictGame a W)) := by sorry

end FairCoreImputations
