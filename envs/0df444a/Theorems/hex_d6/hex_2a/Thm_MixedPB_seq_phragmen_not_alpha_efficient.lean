-- Prove2me | Theorems.hex_d6.hex_2a.Thm_MixedPB_seq_phragmen_not_alpha_efficient
-- name    : MixedPB.seq_phragmen_not_alpha_efficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:56:39.612289+00:00
-- url     : https://prove2.me/theorems/d62acb6d-4e20-547c-afd9-d0cc79bb728c
-- title:
--   Seq-Phragmén is not $\alpha$-efficient up to one project for any $\alpha$
-- statement:
--   Sequential Phragmén (Seq-Phragmén) can be arbitrarily inefficient: even with the whole budget $B$, it may fail to be $\alpha$-efficient up to one project for any fixed budget share $\alpha\in(0,1]$.
--
--   For every $\alpha\in(0,1]$ there is a participatory-budgeting instance on which Seq-Phragmén has an outcome, started from zero loads and $P_0=\emptyset$. Moreover, **every** such outcome $P^*$ has two properties:
--
--   1. some feasible set $Q$ with $c(Q)\le\alpha B$ has strictly larger utilitarian welfare than $P^*$;
--   2. for every project $p\notin P^*$, some feasible set $Q$ with $c(Q)\le \alpha B$ has strictly larger utilitarian welfare than $P^*\cup\{p\}$.
--
--   Here utilitarian welfare is $uw(S)=\sum_{i\in N}c(A_i\cap S)$. In other words, $P^*$ is not $\alpha$-efficient up to one project, which is the benchmark that Greedy meets with a budget share of $\alpha$ (Proposition 2).
--
--   A witness has $K\ge 2/\alpha$ voters and $M=2K+3$, with budget $B=MK$:
--
--   1. each voter owns $M$ private projects of cost $1$;
--   2. there are $M$ shared projects, each approved by every voter and costing $K+1$.
--
--   Seq-Phragmén always buys a private project of a least-loaded voter before any shared project, so it spends the whole budget on private projects and attains welfare at most $MK$. Spending only $\alpha B$ on shared projects yields welfare about $\alpha MK^2$, which exceeds $MK+K(K+1)$.
--
--   This result is the efficiency counterpart of the proportionality results for Seq-Phragmén. It formally supports the motivation of the mixed-rules framework: mixing in a Greedy stage is what provides efficiency.
--
--   **Formalization Note** Seq-Phragmén outcomes are given by `IsSeqPhragmenOutcome` with zero initial loads, from the definition module `Def_MixedPB_SeqPhragmen`. $\alpha$-efficiency up to one project is `EfficientUpToOne I (α * B)` from `Def_MixedPB_Efficiency`, the form used in Proposition 2.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmen) and Definition 2 / Proposition 2 (alpha-efficiency up to one project); efficiency axis of Section 6.4 / Figure 6

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_not_alpha_efficient (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) ∧
      ∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q →
        ¬ EfficientUpToOne I (α * I.budget) Q := by sorry

end MixedPB
