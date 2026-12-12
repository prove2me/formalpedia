-- Prove2me | Theorems.hex_69.hex_67.Thm_OfflineStochMatch_Attenuation_side_int_own
-- name    : OfflineStochMatch.Attenuation.side_int_own
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:21:09.143075+00:00
-- url     : https://prove2.me/theorems/696750c1-159b-5778-a51b-87dbffc652f2
-- title:
--   Integrated Poisson lower bound for the side probability with its own masses
-- statement:
--   Fix an edge $e$, an endpoint $r$ of $e$ with finite patience $t_r=n\ge2$, and let $E(r)$ be the edges other than $e$ incident to $r$. Let $p\in[0,1]^E$, $y\in[0,1]^E$, and let $\tilde a$ be the exponential attenuation $e^{-z/2}$ or the linear attenuation $1-z/2$. Let $S(x)$ be the one-sided relaxed probability at $r$ (definition `sideProb`): every $f\in E(r)$ independently arrives before $e$ with probability $x$, is selected with probability $y_f$, survives attenuation with probability $\tilde a(p_fy_f)$, and succeeds with probability $p_f$; $S(x)$ is the probability that no edge of $E(r)$ succeeds and fewer than $n$ of them fail.
--
--   Write
--
--   $$m=\sum_{f\in E(r)}p_fy_f,\qquad F=\sum_{f\in E(r)}(1-p_f)y_f,\qquad \delta=\max\{0,\,F-(n-1)\}$$
--
--   for the kill mass, the failure mass, and the excess of the failure mass over $n-1$. If $m+\delta\le1$, then
--
--   $$\int_0^1 e^{-x(m+\delta)}\,\Pr\big[\mathrm{Pois}(x(F-\delta))<n\big]\,dx\;\le\;\int_0^1 S(x)\,dx .$$
--
--   The left integrand is the Poisson limit of the side probability (many infinitesimal edges, no attenuation) with the same masses, except that any failure mass beyond $n-1$ is counted as kill mass. This is the budget-tight form of `side_int_one`: every pair of budgets $(K,L)$ allowed there gives a pointwise smaller Poisson envelope.
--
--   **Formalization Note** The Poisson cdf is written as an explicit finite sum. The masses $m$, $F$ and $\delta$ are passed as variables together with their defining equations.
-- source:
--   Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, §3.2 pp. 11-15 (one-sided relaxed condition at an endpoint r of e and the bound (9) on its probability); budget-tight form of side_int_one

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb

namespace OfflineStochMatch.Attenuation

theorem side_int_own {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (r : V)
    (n : ℕ) (hn : 2 ≤ n) (htn : t r = n) (m F δ : ℝ)
    (hm : m = ∑ f ∈ otherIncident G e r, p f * y f)
    (hF : F = ∑ f ∈ otherIncident G e r, (1 - p f) * y f)
    (hδ : δ = max 0 (F - ((n : ℝ) - 1))) (hbud : m + δ ≤ 1) :
    ∫ x in (0 : ℝ)..1, Real.exp (-(x * (m + δ))) *
        ∑ k ∈ Finset.range n,
          Real.exp (-(x * (F - δ))) * (x * (F - δ)) ^ k / (k.factorial : ℝ)
      ≤ ∫ x in (0 : ℝ)..1, sideProb G p t y aT e r x := by sorry

end OfflineStochMatch.Attenuation
