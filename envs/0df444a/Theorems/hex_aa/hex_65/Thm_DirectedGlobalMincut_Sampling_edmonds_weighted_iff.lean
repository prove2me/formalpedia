-- Prove2me | Theorems.hex_aa.hex_65.Thm_DirectedGlobalMincut_Sampling_edmonds_weighted_iff
-- name    : DirectedGlobalMincut.Sampling.edmonds_weighted_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:08:57.196067+00:00
-- url     : https://prove2.me/theorems/aa658ad7-f161-5703-b515-6907caf2eb7a
-- title:
--   Edmonds with multiplicities: $k$ arborescences within $w$ iff every rooted cut has weight $\ge k$
-- statement:
--   Edmonds' arborescence packing theorem with multiplicities.
--
--   Let $G$ be a directed graph with root $r$, let $w$ assign a nonnegative integer multiplicity to every arc, and let $k\ge0$. Then there are $k$ spanning $r$-arborescences $A_1,\dots,A_k$ that use every arc $e$ at most $w_e$ times,
--   $$\#\{s:\ e\in A_s\}\le w_e\quad\text{for every } e,$$
--   if and only if every rooted cut has weight at least $k$:
--   $$w(\delta^{\mathrm{in}}(S))\ge k\quad\text{for every nonempty } S\text{ with } r\notin S .$$
--
--   This is the form used in the proof of Theorem 1.1: viewing the integer weights as arc multiplicities, the rooted minimum cut value $\lambda$ equals the maximum number of arborescences packed within the multiplicities.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'By Edmonds' packing theorem [Edm73], viewing weights as edge multiplicities gives lambda edge-disjoint arborescences'; weighted iff form (packing of k arborescences within multiplicities w iff every rooted cut has weight >= k); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem edmonds_weighted_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ) (k : ℕ) :
    (∃ A : Fin k → Finset (Fin m), (∀ s, IsTree G r (A s)) ∧
      ∀ e, (Finset.univ.filter (fun s => e ∈ A s)).card ≤ w e) ↔
    ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e := by sorry

end DirectedGlobalMincut.Sampling
