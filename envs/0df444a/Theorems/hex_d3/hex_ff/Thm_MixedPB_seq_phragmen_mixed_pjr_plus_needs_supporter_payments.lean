-- Prove2me | Theorems.hex_d3.hex_ff.Thm_MixedPB_seq_phragmen_mixed_pjr_plus_needs_supporter_payments
-- name    : MixedPB.seq_phragmen_mixed_pjr_plus_needs_supporter_payments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:08:43.776838+00:00
-- url     : https://prove2.me/theorems/d3fffb17-708f-530f-b5cf-fbbc802c9672
-- title:
--   Mixed Seq-Phragmén PJR+ needs supporter-only pre-allocation payments
-- statement:
--   The supporter-only payment hypothesis in the PJR+ guarantee for *pre-allocation followed by Sequential Phragmén* cannot be dropped.
--
--   There exist an approval-based participatory budgeting instance $I$ (voters $N$, $|N|=n$, approval sets $A_i$, costs $c$, budget $B$), a share $\alpha\in(0,1]$, a pre-allocated set $P_0$, and a payment scheme $y$ with the following properties:
--
--   1. Payments are nonnegative: $y_{q,i}\ge 0$ for all $q,i$.
--   2. Each pre-allocated project is fully paid: $\sum_i y_{q,i}=c(q)$ for $q\in P_0$.
--   3. Sequential Phragmén with budget $c(P_0)+\alpha B$, started from $P_0$ and the loads $\pi_i=\sum_{q\in P_0}y_{q,i}$, has at least one outcome.
--   4. *Every* such outcome $Q$ violates $\alpha$-budget PJR+: some nonempty group $N'$ and some project $p\notin Q$ approved by all of $N'$ satisfy
--   $$
--   c\Big(\big\{q\in Q: q\in A_i\text{ for some }i\in N'\big\}\Big)+c(p)\;\le\;\frac{\alpha\,|N'|\,B}{n}.
--   $$
--
--   A witness has two voters, $B=4$ and $\alpha=1$. Project $q_0$ costs $10$ and is approved by voter $0$; it forms $P_0$, but voter $1$ pays for all of it. Project $q_1$ costs $4$ and is approved by voter $0$. Project $q_2$ costs $1$ and is approved by voter $1$.
--
--   The payment scheme satisfies everything required in [the positive result](p2m:theorem/3e7256f6-8470-5816-9423-02cb84676cc3) except that a non-supporter pays. That theorem therefore depends essentially on its hypothesis that only supporters pay.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, mixed-rule framework and Appendix E (Sequential Phragmen); sharpness of MixedPB.seq_phragmen_mixed_pjr_plus_from_supporter_payments

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_mixed_pjr_plus_needs_supporter_payments :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (α : ℝ) (P₀ : Finset (Fin m)) (y : Fin m → Fin n → ℝ),
      0 < α ∧ α ≤ 1 ∧ (∀ q i, 0 ≤ y q i) ∧ (∀ q ∈ P₀, ∑ i, y q i = I.cost q) ∧
      (∃ Q, IsSeqPhragmenOutcome I (costSet I P₀ + α * I.budget) (fun i => ∑ q ∈ P₀, y q i) P₀ Q) ∧
      ∀ Q, IsSeqPhragmenOutcome I (costSet I P₀ + α * I.budget) (fun i => ∑ q ∈ P₀, y q i) P₀ Q →
        ∃ N' : Finset (Fin n), N'.Nonempty ∧ ∃ p ∈ commonApproved I N' \ Q,
          costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p
            ≤ α * (N'.card : ℝ) * I.budget / (n : ℝ) := by sorry

end MixedPB
