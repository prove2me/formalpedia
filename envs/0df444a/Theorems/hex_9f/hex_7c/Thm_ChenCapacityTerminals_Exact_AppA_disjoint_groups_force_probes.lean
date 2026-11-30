-- Prove2me | Theorems.hex_9f.hex_7c.Thm_ChenCapacityTerminals_Exact_AppA_disjoint_groups_force_probes
-- name    : ChenCapacityTerminals.Exact.AppA.disjoint_groups_force_probes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:19:20.392138+00:00
-- url     : https://prove2.me/theorems/9f7c24c7-2982-49b3-ae84-bd6d1e353418
-- title:
--   Prop. A.1: greedy covers every group, so $16(d/64)$ disjoint private groups force $d/4$ distinct probes
-- statement:
--   This formalizes the probe-count step in the proof of Proposition A.1 of the source: "Each private pair has sixteen disjoint full groups involving only its private fillers, so hitting those groups requires at least $16(d/64)=d/4$ probes." The proposition states that "the specified first batch at $d_0=d$ selects at least $d/4$ distinct terminals".
--
--   Let $V$ be the candidate vertices and $\mathcal G$ a list of groups. Let greedy run to completion on $\mathcal G$ with selection sequence $g_1,g_2,\dots$: at each step it selects a vertex of $V$ in the largest positive number of uncovered groups and removes the groups containing it. Then:
--   1. every group of $\mathcal G$ contains a selected vertex;
--   2. if $\mathcal D\subseteq\mathcal G$ is a family of pairwise disjoint groups, the number of distinct selected vertices is at least $|\mathcal D|$;
--   3. in particular, suppose $64\mid d$ and $\mathcal D$ consists of sixteen groups for each of the $d/64$ private padding pairs, so $|\mathcal D|=16(d/64)$. Then greedy selects at least $d/4$ distinct vertices.
--
--   Item 3 is the lower bound on the size of the first batch in Proposition A.1. The groups of distinct private pairs use disjoint sets of private fillers, so all $16(d/64)$ groups are pairwise disjoint.
--
--   **Formalization Note.** Greedy is the mission's operational relation `Greedy V groups gl`. It ends only when the list of uncovered groups is empty. Distinct selections are counted as `gl.toFinset.card`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix A, Proposition A.1 ('the specified first batch at d0 = d selects at least d/4 distinct terminals', p. 13) and its proof (p. 14: 'Each private pair has sixteen disjoint full groups involving only its private fillers, so hitting those groups requires at least 16(d/64) = d/4 probes').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace ChenCapacityTerminals.Exact.AppA

theorem disjoint_groups_force_probes (V : Finset ℕ) (groups : List (Finset ℕ)) (gl : List ℕ) (hG : Greedy V groups gl)
    (D : Finset (Finset ℕ)) (hD : ∀ g ∈ D, g ∈ groups) (hdisj : (D : Set (Finset ℕ)).PairwiseDisjoint id) :
    -- greedy terminates only when every group contains a selected vertex ...
    (∀ g ∈ groups, ∃ v ∈ gl, v ∈ g) ∧
    -- ... so pairwise disjoint groups force at least as many distinct selections ...
    D.card ≤ gl.toFinset.card ∧
    -- ... and d/64 private pairs with sixteen disjoint groups each force d/4 probes
    (∀ d : ℕ, D.card = 16 * (d / 64) → 64 ∣ d → d / 4 ≤ gl.toFinset.card) := by sorry

end ChenCapacityTerminals.Exact.AppA
