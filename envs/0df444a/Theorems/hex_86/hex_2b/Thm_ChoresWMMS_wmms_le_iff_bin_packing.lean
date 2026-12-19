-- Prove2me | Theorems.hex_86.hex_2b.Thm_ChoresWMMS_wmms_le_iff_bin_packing
-- name    : ChoresWMMS.wmms_le_iff_bin_packing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:02:55.144378+00:00
-- url     : https://prove2.me/theorems/862bffe0-7d67-5958-b010-349549cb1fc9
-- title:
--   $\mathrm{WMMS}_i\le w_i t\iff$ items pack into bins of sizes $t\,w_k$ (for agent $i$'s costs)
-- statement:
--   WMMS versus bin packing with variable bin sizes (the duality behind the PTAS of Appendix A.2).
--
--   Let $I$ be an instance with positive weights $w_k$, let $i$ be an agent and $t\in\mathbb R$. Then
--   $$
--   \mathrm{WMMS}_i\ \le\ w_i\,t\quad\Longleftrightarrow\quad \exists\text{ allocation }B\ \text{with}\ v_i(B_k)\le t\,w_k\ \text{ for every agent }k .
--   $$
--
--   In words: $\mathrm{WMMS}_i/w_i$ is the least $t$ such that agent $i$'s cost function can pack all items into bins of sizes $t\,w_1,\dots,t\,w_n$. In the scheduling language of Appendix A.2, this says the makespan on related machines of speeds $w_k$ is at most $t$ iff the jobs fit into bins of capacity $t\,w_k$. This is exactly the decision problem that the dual-approximation algorithm of Hochbaum–Shmoys solves approximately for each guess $t$ (cf. [wmms_dual_search](p2m:theorem/5239632b-0108-5ac7-a5fb-47eb1611e261)).
-- source:
--   arXiv:2510.06581v2, Section 2 (p. 5) WMMS definition; Appendix A.2 (p. 29) WMMS_i as minimum makespan on related machines; [21] Hochbaum & Shmoys, SIAM J. Comput. 17(3):539-551, 1988 (dual approximation via bin packing with variable bin sizes).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_le_iff_bin_packing {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hw : ∀ k, 0 < I.w k) (i : N) (t : ℝ) :
    WMMS I i ≤ I.w i * t ↔ ∃ B : M → N, ∀ k, I.cost i (bundle B k) ≤ t * I.w k := by sorry

end ChoresWMMS
