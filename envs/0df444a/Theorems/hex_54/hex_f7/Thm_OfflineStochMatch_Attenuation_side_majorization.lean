-- Prove2me | Theorems.hex_54.hex_f7.Thm_OfflineStochMatch_Attenuation_side_majorization
-- name    : OfflineStochMatch.Attenuation.side_majorization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:57:41.850416+00:00
-- url     : https://prove2.me/theorems/54f78dd7-edfd-5884-aa04-64dc5bece540
-- title:
--   One-sided Poisson envelope in cumulative form: $\int_0^Z e^{-x(1-p_ey_e)}\Pr[\mathrm{Pois}(x(t_r-1))<t_r]\,dx\le\int_0^Z \mathrm{sideProb}_r$
-- statement:
--   Let $G=(V,E)$ be a finite graph, $p_f\in[0,1]$ edge probabilities, $t_v$ patience values, and $y$ a feasible solution of LP (3). So $0\le y_f\le1$, $\sum_{f\in\delta(v)}p_fy_f\le1$, and $\sum_{f\in\delta(v)}y_f\le t_v$ whenever $t_v<\infty$. Let $\tilde a(z)=e^{-z/2}$ or $\tilde a(z)=1-z/2$. Fix an edge $e$ and an endpoint $r$ of $e$ with finite patience $t_r=n\ge2$, and write $w=p_ey_e$.
--
--   Let $\mathrm{sideProb}_r(x)$ be the one-sided relaxed probability of the SideProb definition file. It is the probability that, when every edge $f\in E(r)=\delta(r)\setminus\{e\}$ independently arrives before $e$ with probability $x$ and is probed with probability $y_f\tilde a(p_fy_f)$, no early edge is probed successfully and fewer than $n$ early edges are probed.
--
--   Then for every $Z\in[0,1]$,
--
--   $$\int_0^Z e^{-x(1-w)}\sum_{k=0}^{n-1}e^{-x(n-1)}\frac{\big(x(n-1)\big)^k}{k!}\,dx\;\le\;\int_0^Z \mathrm{sideProb}_r(x)\,dx .$$
--
--   The left integrand is the Poisson envelope $e^{-x(1-w)}\Pr[\mathrm{Pois}(x(n-1))<n]$, which the source uses as the lower bound (9) for $\Pr[Q_0(r)<t_r\mid\pi(e)=x]\,e^{-x\,y(E_1(r))}$. The inequality is the cumulative (majorization) form of that bound. It holds with equality in the Poisson limit of many tiny edges.
--
--   With edge probabilities in $\{0,1\}$ the bound even holds pointwise in $x$. For fractional $p_f$ it fails pointwise near $x=1$, which is why only the cumulative form is asserted. Together with the integration-by-parts lemma for products of non-increasing functions, it gives the lower bound on $\int_0^1\mathrm{sideProb}_u\,\mathrm{sideProb}_v$ used for Theorem 1.
-- source:
--   Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, §3.2 pp. 11–15: the per-endpoint lower bounds (9) (via Lemmas 3 and 4) and the exchange inequality (18) behind Lemma 6, here in cumulative-integral form and for fractional edge probabilities p_f (Lemma 2's reduction to p_f ∈ {0,1} is not valid)

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb

namespace OfflineStochMatch.Attenuation

theorem side_majorization {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : LPFeasible G p t y)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (r : V) (hr : r ∈ G.ends e)
    (n : ℕ) (hn : 2 ≤ n) (htn : t r = n) (Z : ℝ) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) :
    ∫ x in (0 : ℝ)..Z, Real.exp (-(x * (1 - p e * y e))) *
        ∑ k ∈ Finset.range n,
          Real.exp (-(x * ((n : ℝ) - 1))) * (x * ((n : ℝ) - 1)) ^ k / (k.factorial : ℝ)
      ≤ ∫ x in (0 : ℝ)..Z, sideProb G p t y aT e r x := by sorry

end OfflineStochMatch.Attenuation
