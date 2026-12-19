-- Prove2me | Theorems.hex_ce.hex_f8.Thm_MixedPB_seq_phragmen_mixed_ejr_plus_for_small_groups
-- name    : MixedPB.seq_phragmen_mixed_ejr_plus_for_small_groups
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:16:00.532813+00:00
-- url     : https://prove2.me/theorems/cef8b441-627f-5cb8-ab80-5f01b723d722
-- title:
--   Mixed Seq-Phragmén: $\alpha/n$-EJR+ and small-group EJR+
-- statement:
--   This is an EJR+ guarantee for small groups under the mixed rule *pre-allocation followed by Sequential Phragmén*.
--
--   Let $I$ be an approval-based participatory budgeting instance with voters $N$ ($|N|=n$), approval sets $A_i$, positive costs $c$, and budget $B$. Let $\alpha\ge 0$, and let $P_0$ be a pre-selected set paid for by a payment scheme $y$ with three properties:
--
--   1. $y_{q,i}\ge0$ for all $q,i$;
--   2. $y_{q,i}=0$ unless $q\in A_i$;
--   3. $\sum_i y_{q,i}=c(q)$ for $q\in P_0$.
--
--   Equal-Split is one such scheme. Let $Q$ be any outcome of Sequential Phragmén run from $P_0$ with initial loads $\pi_i=\sum_{q\in P_0}y_{q,i}$ and budget $c(P_0)+\alpha B$. Write $\mu_i(Q)=c(Q\cap A_i)$ for the cost satisfaction of voter $i$.
--
--   Then for every $\beta\in\mathbb R$:
--
--   1. For every nonempty group $N'$ with $\beta|N'|\le1$ and every project $p\notin Q$ approved by all of $N'$, some $i\in N'$ satisfies
--   $$
--   \frac{\beta\,|N'|\,\alpha B}{n}<\mu_i(Q)+c(p).
--   $$
--   2. Taking $\beta=1/n$, the outcome $Q$ satisfies $\tfrac{\alpha}{n}$-EJR+ with respect to $B$: for every nonempty $N'$ and every commonly approved $p\notin Q$, some $i\in N'$ has
--   $$
--   \frac{\alpha}{n}\cdot\frac{|N'|B}{n}<\mu_i(Q)+c(p).
--   $$
--
--   This is the seeded counterpart of the $1/n$-EJR+ guarantee of plain Sequential Phragmén, applied to the phase-two budget $\alpha B$. It shows that the paper's adaptation keeps Sequential Phragmén's (weak) EJR+ guarantee.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 and Appendix E (adapted Sequential Phragmen with pre-allocation loads); EJR+ as in Definition (alpha-budget EJR+) of the paper / Brill & Peters (EC 2023)

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_mixed_ejr_plus_for_small_groups {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (P₀ Q : Finset P)
    (y : P → Fin n → ℝ) (hy0 : ∀ q i, 0 ≤ y q i)
    (hyA : ∀ q i, q ∉ I.approvals i → y q i = 0)
    (hysum : ∀ q ∈ P₀, ∑ i, y q i = I.cost q)
    (hQ : IsSeqPhragmenOutcome I (costSet I P₀ + α * I.budget)
      (fun i => ∑ q ∈ P₀, y q i) P₀ Q) (β : ℝ) :
    (∀ N' : Finset (Fin n), N'.Nonempty → β * (N'.card : ℝ) ≤ 1 →
      ∀ p ∈ commonApproved I N' \ Q, ∃ i ∈ N',
        β * (N'.card : ℝ) * (α * I.budget) / (n : ℝ) < costSatisfaction I i Q + I.cost p) ∧
    EJRPlus I (α / (n : ℝ)) Q := by sorry

end MixedPB
