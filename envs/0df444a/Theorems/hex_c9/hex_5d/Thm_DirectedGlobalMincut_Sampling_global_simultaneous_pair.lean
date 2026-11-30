-- Prove2me | Theorems.hex_c9.hex_5d.Thm_DirectedGlobalMincut_Sampling_global_simultaneous_pair
-- name    : DirectedGlobalMincut.Sampling.global_simultaneous_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:42:13.933857+00:00
-- url     : https://prove2.me/theorems/c95df2e6-c3f9-5ecc-8235-f62c8afb23d3
-- title:
--   Arborescences in $G$, $G^{\mathrm{rev}}$ 1-respecting all extremal global min cuts
-- statement:
--   Two arborescences 1-respect all extremal global minimum cuts on both sides of the root.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with nonnegative arc weights $w$, let $r\in V$, and let $G^{\mathrm{rev}}$ be the reverse graph. Let $\lambda>0$ be the global minimum cut value: $w(\delta^-(S))\ge\lambda$ for every cut $\emptyset\ne S\subsetneq V$, with equality for every global minimum cut. Then there are a spanning $r$-arborescence $T$ of $G$ and a spanning $r$-arborescence $T'$ of $G^{\mathrm{rev}}$ such that:
--
--   1. $|T\cap\delta^-_G(S)|=1$ for every inclusion-minimal global minimum cut $S$ with $r\notin S$;
--   2. $|T'\cap\delta^-_{G^{\mathrm{rev}}}(V\setminus S)|=1$ for every inclusion-maximal global minimum cut $S$ with $r\in S$.
--
--   This is the existence form of the two-sided sampling in Theorem 1.1. With the exact guess $q=w/\lambda$, Edmonds' theorem gives domination in both $G$ and $G^{\mathrm{rev}}$, so marginal contraction kernels exist on both sides. `one_respect_minimal_global_cuts` and `one_respect_maximal_global_cuts_rev` bound the failure probabilities by $(n-1)(n-2)2^{-t}<1$ for $t$ large. Hence suitable arborescences exist.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: exact guess q = w/lambda, sampling in G for cuts avoiding r and in the reverse graph for cuts containing r); existence form via the probabilistic method; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_simultaneous_pair {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsCut S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∀ S, IsMinimumCut G w S → ∑ e ∈ G.enteringArcs S, w e = lam) :
    ∃ T T', IsTree G r T ∧ IsTree (reverseGraph G) r T' ∧
      (∀ S, IsMinimumCut G w S → (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) →
        r ∉ S → OneRespects G T S) ∧
      (∀ S, IsMinimumCut G w S → (∀ S', IsMinimumCut G w S' → S ⊆ S' → S' = S) →
        r ∈ S → OneRespects (reverseGraph G) T' (Finset.univ \ S)) := by sorry

end DirectedGlobalMincut.Sampling
