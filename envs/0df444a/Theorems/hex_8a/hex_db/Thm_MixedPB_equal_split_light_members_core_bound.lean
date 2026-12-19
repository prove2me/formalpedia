-- Prove2me | Theorems.hex_8a.hex_db.Thm_MixedPB_equal_split_light_members_core_bound
-- name    : MixedPB.equal_split_light_members_core_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:05:09.253134+00:00
-- url     : https://prove2.me/theorems/8adb2b3f-2add-521e-a6c0-73915d25308a
-- title:
--   Light-members core bound for Equal-Split after Greedy
-- statement:
--   **Core estimate for Equal-Split after Greedy (light-members bound).**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Let $\pi$ be the Equal-Split payments $\pi_i=\sum_{q\in P_0\cap A_i}c(q)/|N_q|$. Let $b\ge0$ and $\pi\ge0$, and let $L\ge0$ be a common lower bound on the endowments, $L\le\pi_i+b_i$ for all $i$. Let $P^*$ be any MES outcome with cost satisfaction from $P_0$ with budgets $b$.
--
--   Then for every nonempty group $N'$, every project $p\notin P^*$ approved by all of $N'$, and every $\theta>1$, some $m\in N'$ satisfies
--   $$
--   (\theta-1)\,|N'|\,L\;<\;\theta\big(c(A_m\cap P^*)+(\theta+1)\,c(p)\big).
--   $$
--
--   This is the key estimate behind the corrected forms of Theorem 3 (PDF p. 12). By the [Equal-Split low-support bound](p2m:theorem/fcee24e2-806a-5a02-b7aa-00fab3607869), the members of $N'$ who pay at least $\theta c(p)/|N'|$ for projects with fewer supporters than $p$ are fewer than $|N'|/\theta$. The MES core estimate applied to the remaining members yields the inequality. It gives the constant-factor results [c15b10af](p2m:theorem/c15b10af-9470-5f5f-8059-aecc26215383), [8f5d38d0](p2m:theorem/8f5d38d0-e62e-55db-a874-72661d9483fb) and [b658d22f](p2m:theorem/b658d22f-a0eb-5b7d-a6a2-3aa968e6fefb).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12) and its proof (Appendix A.2); Definitions 7-9

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem equal_split_light_members_core_bound {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (π b : Fin n → ℝ) (L : ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hb0 : ∀ i, 0 ≤ b i) (hπ0 : ∀ i, 0 ≤ π i) (hL : ∀ i, L ≤ π i + b i) (hL0 : 0 ≤ L)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (N' : Finset (Fin n)) (hne : N'.Nonempty) (p : P)
    (hp : p ∈ commonApproved I N' \ Pstar) (θ : ℝ) (hθ : 1 < θ) :
    ∃ m ∈ N', (θ - 1) * ((N'.card : ℝ) * L) <
      θ * (costSatisfaction I m Pstar + (θ + 1) * I.cost p) := by sorry

end MixedPB
