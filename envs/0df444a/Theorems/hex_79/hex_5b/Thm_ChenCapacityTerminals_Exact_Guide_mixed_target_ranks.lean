-- Prove2me | Theorems.hex_79.hex_5b.Thm_ChenCapacityTerminals_Exact_Guide_mixed_target_ranks
-- name    : ChenCapacityTerminals.Exact.Guide.mixed_target_ranks
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:20.811606+00:00
-- url     : https://prove2.me/theorems/795b362d-8c0f-417d-a17f-da2c06007d92
-- title:
--   Lemma 2.3: same-rank mixed targets are disjoint, with ranks in $[1,\lfloor\log_2 n\rfloor]$
-- statement:
--   This is the rank argument for mixed targets in the proof of Lemma 2.3 (charging entries of a guide tree).
--
--   Let $\mathcal F$ be a family of vertex sets (the mixed target parts) with the following properties:
--
--   1. $\mathcal F$ is laminar: any two members are nested or disjoint;
--   2. strictly nested members at least double in size: $A\subsetneq B$ implies $|B|\ge 2|A|$;
--   3. every member has at least two and at most $n$ vertices.
--
--   Define the rank of $C\in\mathcal F$ as $\lfloor\log_2|C|\rfloor$. Then:
--
--   - distinct members of the same rank are disjoint;
--   - every rank lies between $1$ and $\lfloor\log_2 n\rfloor$, so there are at most $\lfloor\log_2 n\rfloor$ rank classes.
--
--   In the paper, "two strictly nested mixed targets $A\subsetneq B$ satisfy $|B|\ge 2|A|$ because the smaller is a nonheavy child and its parent lies in $B$. Thus targets of the same rank $\lfloor\log_2|C|\rfloor$ are disjoint. Each has at least two vertices, giving at most $\lfloor\log_2 n\rfloor$ ranks." Each rank class then charges at most $f(X)$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.3, proof of Lemma 2.3, paragraph 'Two strictly nested mixed targets A ⊊ B satisfy |B| ≥ 2|A| ... giving at most ⌊log2 n⌋ ranks'.

import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Guide

theorem mixed_target_ranks {α : Type} [DecidableEq α] (F : Finset (Finset α)) (n : ℕ)
    (hlam : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (hdbl : ∀ A ∈ F, ∀ B ∈ F, A ⊂ B → 2 * A.card ≤ B.card)
    (hsize : ∀ A ∈ F, 2 ≤ A.card ∧ A.card ≤ n) :
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Nat.log 2 A.card = Nat.log 2 B.card → Disjoint A B) ∧
    (∀ A ∈ F, 1 ≤ Nat.log 2 A.card ∧ Nat.log 2 A.card ≤ Nat.log 2 n) := by sorry

end ChenCapacityTerminals.Exact.Guide
