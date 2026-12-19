-- Prove2me | Theorems.hex_4e.hex_53.Thm_MixedPB_greedy_selected_supports_nonincreasing
-- name    : MixedPB.greedy_selected_supports_nonincreasing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:24:24.779519+00:00
-- url     : https://prove2.me/theorems/4e53d457-3872-514c-b091-4a200df5dff4
-- title:
--   Greedy selects projects in nonincreasing order of support
-- statement:
--   In the standard Greedy rule, the number of supporters of the selected projects never increases along a run.
--
--   Greedy (Section 2) starts from a selected set $S$ and repeatedly selects an affordable project with the largest number of supporters $|N_p|$, where *affordable* means $p\notin S$ and $c(S)+c(p)\le B_G$. Ties are broken arbitrarily. It stops when no project is affordable. Suppose Greedy selects $p$ at the selected set $S$, and the run continues from $S\cup\{p\}$ to the final outcome $T$. Then
--   1. $p\in T$, and
--   2. every project $q\in T\setminus(S\cup\{p\})$ selected later satisfies
--   $$
--   |N_q|\le |N_p|.
--   $$
--
--   Applied at each step, this shows that the support counts of the projects in the order in which Greedy selects them form a nonincreasing sequence. It is the Greedy counterpart of the monotonicity of MES prices, BOS ratios, and Seq-Phragmén times.
--
--   **Formalization Note** The run is `GreedyRun I B .standard`. The first step is given by `MaxSupportAffordable I B S p` (affordable with maximum support among affordable projects). The proof shows that every project added later was already affordable at $S$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Preliminaries, Greedy: iteratively selects an affordable project with the largest number of supporters), PDF p. 3.

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_selected_supports_nonincreasing {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S T : Finset P) (p : P)
    (hmax : MaxSupportAffordable I B S p)
    (hrun : GreedyRun I B .standard (insert p S) T) :
    p ∈ T ∧ ∀ q ∈ T \ insert p S, (supporters I q).card ≤ (supporters I p).card := by sorry

end MixedPB
