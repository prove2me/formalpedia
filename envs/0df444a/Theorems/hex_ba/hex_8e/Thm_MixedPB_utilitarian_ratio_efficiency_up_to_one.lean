-- Prove2me | Theorems.hex_ba.hex_8e.Thm_MixedPB_utilitarian_ratio_efficiency_up_to_one
-- name    : MixedPB.utilitarian_ratio_efficiency_up_to_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:40:19.186976+00:00
-- url     : https://prove2.me/theorems/ba8e640b-fd41-5ff0-bf41-2d615803fd06
-- title:
--   Utilitarian ratio and efficiency up to one project (Definition 2)
-- statement:
--   This result shows that Definition 2 (the utilitarian ratio) is well defined, and that it matches the cross-multiplied form of *efficiency up to one project* used on the platform.
--
--   Let $I$ be a participatory budgeting instance and let $B\ge 0$ be a budget. Utilitarian welfare under cost satisfaction is
--
--   $$
--   uw(S)=\sum_{i\in N} c(S\cap A_i).
--   $$
--
--   Then:
--
--   1. there is a feasible outcome $\hat P$ (that is, $c(\hat P)\le B$) maximizing $uw$ among all feasible outcomes;
--   2. if $uw(\hat P)>0$, then for every outcome $P^*\subseteq P$, $P^*$ is efficient up to one project (in the cross-multiplied sense of `EfficientUpToOne`) if and only if
--
--   $$
--   \frac{uw(P^*)}{uw(\hat P)}\ge 1 \quad\text{or}\quad \exists\, p\in P\setminus P^*:\ \frac{uw(P^*\cup\{p\})}{uw(\hat P)}\ge 1 .
--   $$
--
--   The second disjunct is the paper's wording: "there exists $p\in P\setminus P^*$ such that the utilitarian ratio of $P^*\cup\{p\}$ is at least $1$". The first disjunct covers the boundary case $P^*=P$, where no project can be added. The result therefore justifies replacing the ratio by the comparison $uw(Q)\le uw(\cdot)$ for every feasible $Q$, a form that does not depend on choosing a particular maximizer $\hat P$.
--
--   **Formalization Note** The ratio is the real division `welfare I S / welfare I Phat`. Positivity of $uw(\hat P)$ is needed for the ratio to be meaningful. It holds as soon as some single project is affordable, because every project has a supporter and a positive cost.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 2, PDF p. 3, Definition 2 (utilitarian ratio) and the definition of efficiency up to one project

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency

set_option autoImplicit false

namespace MixedPB

theorem utilitarian_ratio_efficiency_up_to_one {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (hB : 0 ≤ B) (Pstar : Finset P) :
    ∃ Phat : Finset P, FeasibleAt I B Phat ∧
      (∀ Q, FeasibleAt I B Q → welfare I Q ≤ welfare I Phat) ∧
      (0 < welfare I Phat →
        (EfficientUpToOne I B Pstar ↔
          (1 ≤ welfare I Pstar / welfare I Phat ∨
            ∃ p ∉ Pstar, 1 ≤ welfare I (insert p Pstar) / welfare I Phat))) := by sorry

end MixedPB
