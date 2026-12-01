-- Prove2me | Theorems.hex_ce.hex_64.Thm_OfflineStochMatch_Attenuation_sideProb_eq_sum
-- name    : OfflineStochMatch.Attenuation.sideProb_eq_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:24:01.577131+00:00
-- url     : https://prove2.me/theorems/ce64502b-682f-5c11-a636-bd6df7877939
-- title:
--   p. 11 — closed form of the one-sided probability $\mathrm{sideProb}_r(x)$ as a sum over failed-probe sets
-- statement:
--   Let $G=(V,E)$ be a finite loopless graph, let $e$ be an edge and $r$ a vertex, and write $E(r)=\delta(r)\setminus\{e\}$. Fix real numbers $p_f,y_f$, a function $\tilde a$, attenuation probabilities $a_f=\tilde a(p_fy_f)$, patiences $t$, and $x\in\mathbb R$. Then the one-sided relaxed probability $\mathrm{sideProb}_r(x)$ of the Setting (each edge of $E(r)$ arrives before $e$ independently with probability $x$, with coins $Y_f\sim\mathrm{Ber}(y_f)$, $A_f\sim\mathrm{Ber}(a_f)$, $P_f\sim\mathrm{Ber}(p_f)$) equals
--
--   $$\mathrm{sideProb}_r(x)=\sum_{\substack{F\subseteq E(r)\\ |F|+1\le t_r}}\ \prod_{f\in F} x\,y_f\,a_f\,(1-p_f)\prod_{f\in E(r)\setminus F}\bigl(1-x\,y_f\,a_f\bigr).$$
--
--   Here $F$ is the set of edges of $E(r)$ that arrive early and are probed unsuccessfully. An edge with $B_f=Y_f=A_f=1$ is probed, which happens with probability $xy_fa_f$. The probe fails with probability $xy_fa_f(1-p_f)$, and every edge outside $F$ must not be probed at all.
--
--   This is the factorization used on p. 11 of the paper after conditioning on $\pi(e)=x$. It is stated here for arbitrary $p_f$, without the reduction of Lemma 2 to $p_f\in\{0,1\}$. It turns the $2^{4|E|}$-term average defining $\mathrm{sideProb}$ into an explicit polynomial in $x$, which is the starting point for every analytic bound on it (Lemma 3, Lemma 4, the Poisson comparisons).
--
--   **Formalization Note.** The identity is purely algebraic: no range assumptions on $p,y,\tilde a,x$ are needed, because each unconstrained coin contributes a factor $q+(1-q)=1$. The condition $|F|+1\le t_r$ is taken in $\mathbb N_\infty$, so it holds for all $F$ when $t_r=\infty$.
-- source:
--   Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, §3.2 p. 11: the display before Lemma 3 (conditioning on π(e) = x and factorizing over the edges of E(r)), here without the reduction p_f ∈ {0,1} of Lemma 2

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb

namespace OfflineStochMatch.Attenuation

theorem sideProb_eq_sum {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p : E → ℝ) (t : V → ℕ∞)
    (y : E → ℝ) (aT : ℝ → ℝ) (e : E) (r : V) (x : ℝ) :
    sideProb G p t y aT e r x =
      ∑ F ∈ (otherIncident G e r).powerset.filter (fun F => (F.card : ℕ∞) + 1 ≤ t r),
        (∏ f ∈ F, x * y f * attProb aT p y f * (1 - p f)) *
          ∏ f ∈ otherIncident G e r \ F, (1 - x * y f * attProb aT p y f) := by sorry

end OfflineStochMatch.Attenuation
