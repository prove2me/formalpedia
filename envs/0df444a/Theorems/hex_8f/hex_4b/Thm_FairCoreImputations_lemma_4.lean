-- Prove2me | Theorems.hex_8f.hex_4b.Thm_FairCoreImputations_lemma_4
-- name    : FairCoreImputations.lemma_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:46:10.559108+00:00
-- url     : https://prove2.me/theorems/8f4b7765-7658-5495-a73c-a8266e1cb3cf
-- title:
--   Lemma 4 — the classification needs O(m) calls to a weighted bipartite matching algorithm
-- statement:
--   There is an absolute constant $C$ such that for every bipartite graph with edge set $E$ there are at most $C\,|E|$ calls to a weighted bipartite matching algorithm (each returning the weight of a maximum weight matching of a subgraph), fixed in advance from $E$, and a decoding of their answers into the classification of every agent and every pair into essential, viable and subpar, correct for every weighting with edge set $E$.
--
--   Differences from the source:
--   - encoding: 'can be accomplished in O(m) calls to a weighted bipartite matching algorithm' → an absolute C and a list of at most C·|E| queries (A, B, F) fixed from E, answered by `answer`, with a decoder that sees only the answers; reason: the paper fixes no oracle model; Section 7.1's procedure is non-adaptive, so this is its model; isolated vertices are classified without a call (they are subpar)
--   - encoding: graphs on arbitrary finite vertex sets → finite types in Type (universe 0); reason: every finite instance has an isomorphic copy there
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 4, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 4,
p. 17 (PDF 18): the classification of edges and vertices into essential, viable and subpar can
be accomplished in `O(m)` calls to a weighted bipartite matching algorithm.

**Formalization Note.** Oracle model: a call is a `MatchingQuery` (agents `A ⊆ U`, `B ⊆ V`,
allowed edges `F`) answered with the weight of a maximum weight matching of that subgraph
(`answer`). The constant `C` is absolute (chosen before the instance). For every graph `E`
there are at most `C · |E|` calls, fixed in advance from `E`, and a decoding map from their
answers alone (it never sees the weights) to the classification of every agent and every pair
(Definitions 5, 7), correct for every weighting with edge set `E`. The procedure of Section 7.1
issues its calls non-adaptively, so the non-adaptive model is no restriction; isolated vertices
are classified (subpar) without a call. -/
theorem lemma_4 : ∃ C : ℕ, ∀ (U V : Type) [Fintype U] [Fintype V] (E : Finset (U × V)),
    ∃ qs : List (MatchingQuery U V), qs.length ≤ C * E.card ∧
      ∃ classify : List ℝ → (U ⊕ V → AgentClass) × (U × V → AgentClass),
        ∀ a : U → V → ℝ, (∀ i j, 0 ≤ a i j) → edges a = E →
          classify (qs.map (answer a)) = (vertexClass a, edgeClass a) := by sorry

end FairCoreImputations
