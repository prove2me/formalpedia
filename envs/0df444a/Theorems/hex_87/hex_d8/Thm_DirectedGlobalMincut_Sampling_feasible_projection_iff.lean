-- Prove2me | Theorems.hex_87.hex_d8.Thm_DirectedGlobalMincut_Sampling_feasible_projection_iff
-- name    : DirectedGlobalMincut.Sampling.feasible_projection_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:52:37.795209+00:00
-- url     : https://prove2.me/theorems/87d8b8d0-0d4b-5794-9e91-73f012a04c01
-- title:
--   Feasible flows on $H_T$: projections are exactly the capacity-bounded points of the cut polytope
-- statement:
--   This theorem gives an exact description of the projections of feasible flows on the network $H_T$ of Section 4.1.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $q\in\mathbb R_{\ge0}^E$. In $H_T$ the arc $s_{\mathrm{head}(e)}\to y_e$ has capacity $q(e)$ and all other arcs have infinite capacity. The projection of a flow $g$ is $\pi(g)(e)=g(s_{\mathrm{head}(e)},y_e)$, and $0$ for arcs entering $r$.
--
--   For $h\in\mathbb R^E$, there is a feasible flow $g$ (nonnegative, within capacities, satisfying the demands) with $\pi(g)=h$ if and only if
--
--   1. $0\le h\le q$;
--   2. $h(E)=n-1$;
--   3. $(\mathbf 1_T+h)(\delta^-(S))\ge2$ for every rooted cut $S$ (nonempty $S\subseteq V\setminus\{r\}$).
--
--   The forward direction collects the three properties that Section 4.2 derives from a demand-satisfying flow: the fractional Lemma 3.1(a), Lemma 3.1(b), and Claim 4.1 for Lemma 3.1(c). The backward direction shows these properties lose nothing. In particular, a single max-flow call on $H_T$ (or $H'_T$, by Lemma 4.3) succeeds exactly when some vector $h\le q$ satisfies the fractional Lemma 3.1 conditions. This is weaker than $q$ dominating a point of $\mathcal A_r$, which is the hypothesis of Claim 4.2; compare `feasible_flow_without_domination`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.2 (Claim 4.1 and the fractional Lemma 3.1 (a)-(b), p. 6) and Section 4.3 (Claim 4.2, p. 7): exact characterization of the projections h = g|_E of feasible flows g on H_T with capacities q; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem feasible_projection_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e) (h : Fin m → ℝ) :
    (∃ g, FeasibleFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = h) ↔
    ((∀ e, 0 ≤ h e) ∧ (∀ e, h e ≤ q e) ∧ ∑ e, h e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) := by sorry

end DirectedGlobalMincut.Sampling
