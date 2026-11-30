-- Prove2me | Theorems.hex_84.hex_c7.Thm_DirectedGlobalMincut_Sampling_simultaneous_one_respecting_arborescence
-- name    : DirectedGlobalMincut.Sampling.simultaneous_one_respecting_arborescence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:26:17.03856+00:00
-- url     : https://prove2.me/theorems/84c77288-4244-5883-b0a5-5880f5103faa
-- title:
--   An arborescence 1-respecting all minimal rooted minimum cuts exists
-- statement:
--   Some spanning arborescence 1-respects every minimal rooted minimum cut at once.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$ and nonnegative arc weights $w$. Let $\lambda>0$ be a lower bound on every rooted cut, $w(\delta^-(S))\ge\lambda$ for all rooted cuts $S$, which is attained by every rooted minimum cut. Call a rooted minimum cut *minimal* if it properly contains no other rooted minimum cut. Then there is a spanning $r$-arborescence $T$ with
--   $$|T\cap\delta^-(S)|=1\qquad\text{for every minimal rooted minimum cut } S.$$
--
--   This is the probabilistic-method form of the sampling argument behind Theorem 1.1. With the exact guess $q=w/\lambda$, which lies in the cut polytope by Edmonds' theorem, iterated marginal contraction fails to 1-respect some minimal rooted minimum cut with probability at most $(n-1)(n-2)2^{-t}$ (`one_respect_all_minimal_cuts`). For $t$ large this is below $1$, so some arborescence in the support succeeds.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3, exact guess q = w/lambda in P_T via Edmonds, E[X] <= 1 + 2^{-t}(n-1)) combined with a union bound over the at most n-1 inclusion-minimal rooted minimum cuts (probabilistic method); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem simultaneous_one_respecting_arborescence {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, w e = lam) :
    ∃ T, IsTree G r T ∧ ∀ S, IsRootedMinimum G w r S →
      (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) → OneRespects G T S := by sorry

end DirectedGlobalMincut.Sampling
