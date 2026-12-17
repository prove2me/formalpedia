-- Prove2me | Theorems.hex_64.hex_04.Thm_FairCoreImputations_theorem_1
-- name    : FairCoreImputations.theorem_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:36:57.149827+00:00
-- url     : https://prove2.me/theorems/64046e68-dc71-54c0-8086-34d0cd9427e8
-- title:
--   Theorem 1 — the polytope of LP (2) is integral; its vertices are the matchings
-- statement:
--   For the bipartite graph $G=(U,V,E)$, the polytope of LP (2), $\{x\in\mathbb R^E: x\ge 0,\ \sum_{j}x_{ij}\le 1\ (i\in U),\ \sum_i x_{ij}\le 1\ (j\in V)\}$, is integral: its extreme points are exactly the incidence vectors of the matchings $P\subseteq E$.
--
--   Differences from the source:
--   - reading: its vertices are matchings → the set of extreme points equals the set of incidence vectors of matchings in E; reason: the standard statement [LP86]; it contains integrality and names the vertex set
--   - encoding: variables x_e for e ∈ E → x : U → V → ℝ with x i j = 0 off E; reason: same polytope up to the coordinate embedding
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 1, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 1,
p. 7 (PDF 8): the polytope defined by the constraints of LP (2) is integral; its vertices are
the (incidence vectors of the) matchings of the underlying graph.

**Formalization Note.** The variables of LP (2) are indexed by the edges `E = edges a`; they are
encoded as `x : U → V → ℝ` vanishing off `E` (`matchingPolytope`). "Its vertices are matchings"
is stated as the set equality: the extreme points are exactly the incidence vectors of the
matchings `P ⊆ E`; this contains integrality. Weights are real (the paper's are rational). -/
theorem theorem_1 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) :
    Set.extremePoints ℝ (matchingPolytope a) =
      {x | ∃ P : Finset (U × V), IsMatching (Finset.univ : Finset U) (Finset.univ : Finset V) P ∧
        P ⊆ edges a ∧ x = incidence P} := by sorry

end FairCoreImputations
