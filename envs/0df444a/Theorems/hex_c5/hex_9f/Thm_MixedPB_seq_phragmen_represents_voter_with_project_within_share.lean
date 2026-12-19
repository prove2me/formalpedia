-- Prove2me | Theorems.hex_c5.hex_9f.Thm_MixedPB_seq_phragmen_represents_voter_with_project_within_share
-- name    : MixedPB.seq_phragmen_represents_voter_with_project_within_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:00:31.054756+00:00
-- url     : https://prove2.me/theorems/c59fcfab-2ed8-59e4-aaca-5b0ed9037473
-- title:
--   Sequential Phragmén represents every voter who approves a project costing at most B/n
-- statement:
--   Let $I$ be a participatory-budgeting instance with $n$ voters and budget $B$. Let $T$ be any outcome of the adapted **sequential Phragmén** rule with budget $B$, started from the empty set with zero initial loads.
--
--   If voter $i$ approves some project $q$ with $c(q)\le B/n$, then $i$ is represented in $T$:
--   $$A_i\cap T\neq\emptyset .$$
--
--   This is the same guarantee that MES provides with equal budgets $B/n$: a voter whose approved project fits into one equal share of the budget is never left without any approved project.
--
--   **Corollary (multiwinner setting).** With unit costs and $B\ge n$, every voter who approves at least one project is represented by every outcome of sequential Phragmén.
--
--   **Formalization Note** Sequential Phragmén is the run relation `SeqPhragmenRun` (Appendix E) with initial loads `fun _ => 0`. The statement holds for every tie-breaking.
--
--   **Relation to PJR+.** This is the single-voter case ($N'=\{i\}$) of [PJR+ up to any project for sequential Phragmén](p2m:theorem/a6eff309-455e-54c0-94a7-caebfab56ab2). It is recorded separately because its direct load-invariant proof is short and self-contained.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmén) and Definition 16 (fraction of represented voters).

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_represents_voter_with_project_within_share {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T)
    (i : Fin n) (q : P) (hq : q ∈ I.approvals i) (hc : I.cost q ≤ I.budget / n) :
    (I.approvals i ∩ T).Nonempty := by sorry

end MixedPB
