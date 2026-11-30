-- Prove2me | Theorems.hex_a0.hex_dd.Thm_ChenCapacityTerminals_Exact_AppA_greedy_avoids_targets
-- name    : ChenCapacityTerminals.Exact.AppA.greedy_avoids_targets
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:09:54.396725+00:00
-- url     : https://prove2.me/theorems/a0dd2d17-c4d1-4851-9c51-49425c19f15d
-- title:
--   Prop. A.1: when anchors cover $k$ target groups and targets at most $c<k$, greedy never selects a target
-- statement:
--   This isolates the covering argument in the proof of Proposition A.1 of the source ("No choice of ties exposes the optimum"): "As long as no target vertex has been selected, an unchosen anchor covers $k$ uncovered target groups, and any target vertex covers at most $c<k$ groups in total. Hence greedy never chooses a target before all target groups are covered, or afterward."
--
--   Let $V$ be the candidate vertices, and let $\mathcal G$ be a list of groups, each a finite set of vertices. Greedy repeatedly selects a vertex of $V$ lying in the largest number of still-uncovered groups. The number must be positive, ties are broken arbitrarily, and the groups containing the chosen vertex are then removed. Let $T$ be a set of target vertices and let $c<k$. Assume:
--   1. every target vertex $t\in T$ lies in at most $c$ groups of $\mathcal G$;
--   2. every group $g$ that contains a target vertex also contains an anchor $a\in V\setminus T$, and $a$ lies in at least $k$ groups $g'$ with $g'\subseteq\{a\}\cup T$.
--
--   Then, for every run of greedy and every choice of ties, no selected vertex belongs to $T$.
--
--   In the construction of Proposition A.1, the group of $C_i$ at offset $h$ consists of the $b$ matching tails in $C_{i+h}$, which are target vertices, together with the anchor $a_h$. The anchor $a_h$ lies in the $k$ groups of offset $h$, one for each cluster, and each target tail lies in at most $c=64$ groups. Since $c<k$, no target vertex is probed by the greedy cover.
--
--   **Formalization Note.** Greedy is the mission's operational relation `Greedy V groups gl`. The list `gl` is the selected vertices in order, and `uncoveredCount groups v` counts the remaining groups containing `v`. The statement quantifies over every legal greedy run, so it covers all tie choices.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix A, proof of Proposition A.1, 'No choice of ties exposes the optimum' (p. 14: 'an unchosen anchor covers k uncovered target groups, and any target vertex covers at most c < k groups in total. Hence greedy never chooses a target before all target groups are covered, or afterward').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace ChenCapacityTerminals.Exact.AppA

theorem greedy_avoids_targets (V T : Finset ℕ) (groups : List (Finset ℕ)) (gl : List ℕ) (c k : ℕ) (hck : c < k)
    (hG : Greedy V groups gl)
    -- any target vertex lies in at most c groups in total ...
    (hT : ∀ t ∈ T, uncoveredCount groups t ≤ c)
    -- ... while every group meeting T contains a non-target anchor a ∈ V that lies in at least k
    -- groups made of a and target vertices only
    (hA : ∀ g ∈ groups, ∀ t ∈ T, t ∈ g → ∃ a ∈ V, a ∉ T ∧ a ∈ g ∧
      k ≤ (groups.filter fun g' => a ∈ g' ∧ g' ⊆ insert a T).length) :
    -- then greedy never selects a target vertex
    ∀ v ∈ gl, v ∉ T := by sorry

end ChenCapacityTerminals.Exact.AppA
