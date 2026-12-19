-- Prove2me | Theorems.hex_8f.hex_be.Thm_MixedPB_mes_strong_rate_potential
-- name    : MixedPB.mes_strong_rate_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:25:47.002525+00:00
-- url     : https://prove2.me/theorems/8fbe911d-df3c-510c-8ea3-5ead5a7576df
-- title:
--   Scaled Strong EJR+ potential for MES
-- statement:
--   **A scaled potential for MES that certifies Strong EJR+-type guarantees.**
--
--   Let MES with satisfaction $\mu>0$ run from the pre-selected set $P_0$ with initial budgets $b_i\ge0$ and end in the terminal outcome $P^*$. Fix a project $p\notin P^*$, a voter group $N'$, and a scaling factor $\lambda\ge0$. For a project $q$ write
--   $$
--   A(q)=\frac{c(q)}{|N'\cap N_q|\,\mu(q)},\qquad \nu(q)=\mu(q)\,\min\{A(q),A(p)\},
--   $$
--   and let $U_i(S)=\sum_{q\in S\cap A_i}\nu(q)$ be voter $i$'s $\nu$-weighted satisfaction from a project set $S$. Then the following two conditions cannot both hold.
--
--   1. **The group can afford $p$:**
--   $$
--   c(p)\;\le\;\sum_{i\in N'\cap N_p}\min\Bigl\{\max\bigl(0,\;b_i-\lambda\,(U_i(P^*)-U_i(P_0))\bigr),\;\lambda\,\nu(p)\Bigr\}.
--   $$
--   2. **The group can afford every competitor of $p$:** for every $q\in P^*\setminus P_0$ with $N'\cap N_q\neq\emptyset$ and $A(q)\le A(p)$,
--   $$
--   c(q)\;\le\;\sum_{i\in N'\cap N_q}\min\Bigl\{\max\bigl(0,\;b_i-\lambda\,(U_i(P^*\setminus\{q\})-U_i(P_0))\bigr),\;\lambda\,\nu(q)\Bigr\}.
--   $$
--
--   Here $\nu(q)$ is exactly the per-project term in the definition of Strong EJR+ (Definition 11). With $\lambda=1$ the statement contains the core of the fact that MES satisfies Strong EJR+ up to any project. Larger $\lambda$ lets a group's shortfalls be averaged, which is what is needed when part of the voters' money was spent by an earlier rule. In the same way, the [rate-threshold potential](p2m:theorem/035184dc-4539-51bb-acf2-35603cc9589f) handles EJR+.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 11 (Strong EJR+ up to any project), Section 7.2 / Appendix (MES satisfies Strong EJR+); scaled-cap potential used for Theorem 3 with Strong EJR+.

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem mes_strong_rate_potential {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (P₀ : Finset P)
    (b : Fin n → ℝ) (hb0 : ∀ i, 0 ≤ b i) (u : MESState n P) (hrun : MESRun I μ ⟨P₀, b⟩ u)
    (hterm : MESTerminal I u) (p : P) (hp : p ∉ u.chosen) (N' : Finset (Fin n))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hP : I.cost p ≤ ∑ i ∈ N' ∩ supporters I p, min (max 0 (b i - lam *
      (voterSatisfaction I (fun r => μ r * min (I.cost r / (((N' ∩ supporters I r).card : ℝ) * μ r)) (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p))) i u.chosen -
        voterSatisfaction I (fun r => μ r * min (I.cost r / (((N' ∩ supporters I r).card : ℝ) * μ r)) (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p))) i P₀)))
      (lam * (μ p * min (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p)) (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p)))))
    (hQ : ∀ q ∈ u.chosen, q ∉ P₀ → (N' ∩ supporters I q).Nonempty →
      I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q) ≤ I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p) →
      I.cost q ≤ ∑ i ∈ N' ∩ supporters I q, min (max 0 (b i - lam *
        (voterSatisfaction I (fun r => μ r * min (I.cost r / (((N' ∩ supporters I r).card : ℝ) * μ r)) (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p))) i (u.chosen.erase q) -
          voterSatisfaction I (fun r => μ r * min (I.cost r / (((N' ∩ supporters I r).card : ℝ) * μ r)) (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p))) i P₀)))
        (lam * (μ q * min (I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q)) (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p))))) :
    False := by sorry

end MixedPB
