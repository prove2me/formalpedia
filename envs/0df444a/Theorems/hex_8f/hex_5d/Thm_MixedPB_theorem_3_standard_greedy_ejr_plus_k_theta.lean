-- Prove2me | Theorems.hex_8f.hex_5d.Thm_MixedPB_theorem_3_standard_greedy_ejr_plus_k_theta
-- name    : MixedPB.theorem_3_standard_greedy_ejr_plus_k_theta
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:46:41.19064+00:00
-- url     : https://prove2.me/theorems/8f5d38d0-e62e-55db-a874-72661d9483fb
-- title:
--   Theorem 3 with explicit factor $\frac{\theta-1}{\theta}\min\{1,\frac{k}{\theta+1}\}$ for EJR+ up to $k$ projects
-- statement:
--   **Theorem 3 up to an explicit factor, for EJR+ up to any number of projects.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi_i=\sum_{q\in P_0\cap A_i}c(q)/|N_q|$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   Let $P^*$ be the outcome. For every integer $k\ge1$ and every real $\theta>1$, $P^*$ satisfies $\gamma_{k,\theta}\,\alpha_E$-budget EJR+ up to $k$ projects, where
--   $$
--   \gamma_{k,\theta}=\frac{\theta-1}{\theta}\cdot\min\Big\{1,\frac{k}{\theta+1}\Big\}.
--   $$
--   That is, for every nonempty group $N'$ and every set $Q$ of exactly $k$ projects approved by all of $N'$ and not in $P^*$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(Q)>\gamma_{k,\theta}\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   Particular choices of $\theta$ give:
--
--   1. $\theta=1+\sqrt2$: the factor $3-2\sqrt2\approx0.172$ for EJR+ ($k=1$) and $6-4\sqrt2\approx0.343$ for EJR+ up to two projects ($k=2$);
--   2. $\theta=k-1$: the factor $\frac{k-2}{k-1}$ for $k\ge3$, which tends to $1$ (for $k\ge4$ this choice is optimal; for $k=3$, $\theta=1+\sqrt2$ gives the slightly better $9-6\sqrt2\approx0.515$).
--
--   Theorem 3 of the source claims the factor $1$ for $k=2$. That claim fails ([counterexample for groups of three](p2m:theorem/07928ecc-3f1b-5b46-b52c-0026a94096c2); [no guarantee beyond $703/800$](p2m:theorem/b94f247a-6266-5079-ad54-83acb3276bce)). This theorem generalizes [the constant-factor result](p2m:theorem/c15b10af-9470-5f5f-8059-aecc26215383) ($\theta=2$) and [the asymptotic result](p2m:theorem/b658d22f-a0eb-5b7d-a6a2-3aa968e6fefb) ($\theta=k-1$).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12) and its proof (Appendix A); Definitions 7-9

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_standard_greedy_ejr_plus_k_theta {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) (θ : ℝ) (hθ : 1 < θ) :
    EJRPlusK I (αE * ((θ - 1) / θ) * min 1 ((k : ℝ) / (θ + 1))) k Pstar := by sorry

end MixedPB
