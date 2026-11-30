-- Prove2me | Theorems.hex_82.hex_af.Thm_DirectedGlobalMincut_Sampling_one_respecting_structure
-- name    : DirectedGlobalMincut.Sampling.one_respecting_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:25:22.300084+00:00
-- url     : https://prove2.me/theorems/82aff1c7-75ab-4bb7-a9de-ea21086ca2eb
-- title:
--   A cut 1-respected at $e$ is a parent-closed part of the subtree below $e$
-- statement:
--   Structure of a rooted cut 1-respected by an arborescence.
--
--   Let $T$ be a spanning $r$-arborescence of $G$ and let $S$ be a rooted cut ($S\ne\emptyset$, $r\notin S$) that $T$ 1-respects, with unique entering tree arc $e$: $T\cap\delta^-(S)=\{e\}$. Then
--
--   1. $\mathrm{head}(e)\in S$;
--   2. $S$ lies inside the subtree of $T$ rooted at $\mathrm{head}(e)$, i.e. every $x\in S$ is reachable from $\mathrm{head}(e)$ along tree arcs;
--   3. $S$ is closed under taking tree parents, except at $\mathrm{head}(e)$: for every tree arc $a\ne e$ with $\mathrm{head}(a)\in S$, also $\mathrm{tail}(a)\in S$.
--
--   So a cut 1-respected by $T$ at $e$ is a parent-closed part of the subtree below $e$ that contains its top vertex. These are the candidate sets searched by cut recovery (Theorem 2.1, [CLN+22]) once a 1-respecting arborescence has been sampled.
--
--   **Formalization Note** Tree reachability is the reflexive–transitive closure of the relation "some arc of $T$ goes from $x$ to $y$".
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, p. 2: definition 'It 1-respects a rooted cut S if |T cap delta^-(S)| = 1' and Theorem 2.1 (Cut recovery, [CLN+22, Theorem 2.7]); structural fact used by cut recovery from a 1-respecting arborescence; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
namespace DirectedGlobalMincut.Sampling

theorem one_respecting_structure {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (S : Finset (Fin n)) (hS : IsRootedCut r S) (e : Fin m)
    (he : T ∩ G.enteringArcs S = {e}) :
    G.head e ∈ S ∧
    (∀ x ∈ S, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y)
      (G.head e) x) ∧
    (∀ a ∈ T, a ≠ e → G.head a ∈ S → G.tail a ∈ S) := by sorry

end DirectedGlobalMincut.Sampling
