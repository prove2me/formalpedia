-- Prove2me | Theorems.hex_62.hex_3a.Thm_DirectedGlobalMincut_Sampling_global_min_cut_recoverable
-- name    : DirectedGlobalMincut.Sampling.global_min_cut_recoverable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:51:35.114273+00:00
-- url     : https://prove2.me/theorems/623a37c5-1a54-597d-9fc1-9d6868547fbf
-- title:
--   Some global min cut is 1-respected by an arborescence of $G$ or $G^{\mathrm{rev}}$
-- statement:
--   A global minimum cut is always recoverable from a pair of arborescences.
--
--   Let $G=(V,E)$ be a digraph with nonnegative arc weights $w$, let $r\in V$, and let $G^{\mathrm{rev}}$ be the reverse graph. Let $\lambda>0$ be the global minimum cut value, attained by some cut. Then there are spanning $r$-arborescences $T$ of $G$ and $T'$ of $G^{\mathrm{rev}}$, and a global minimum cut $S$, such that either
--
--   1. $r\notin S$ and $|T\cap\delta^-_G(S)|=1$, or
--   2. $r\in S$ and $|T'\cap\delta^-_{G^{\mathrm{rev}}}(V\setminus S)|=1$.
--
--   This is the correctness skeleton of Theorem 1.1. A minimum $1$-respecting cut computation (Theorem 2.1) on $T$ in $G$ and on $T'$ in $G^{\mathrm{rev}}$ returns a cut of weight $\lambda$. The proof starts from any global minimum cut $S_0$. If $r\notin S_0$, it shrinks $S_0$ to a minimal global minimum cut; if $r\in S_0$, it enlarges $S_0$ to a maximal one. `global_simultaneous_pair` then applies.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: some global minimum cut is 1-respected by an arborescence of G or, via its complement, of the reverse graph, so Theorem 2.1 recovers it); existence form; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_min_cut_recoverable {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsCut S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∀ S, IsMinimumCut G w S → ∑ e ∈ G.enteringArcs S, w e = lam)
    (hex : ∃ S, IsMinimumCut G w S) :
    ∃ T T', IsTree G r T ∧ IsTree (reverseGraph G) r T' ∧
      ∃ S, IsMinimumCut G w S ∧
        ((r ∉ S ∧ OneRespects G T S) ∨
          (r ∈ S ∧ OneRespects (reverseGraph G) T' (Finset.univ \ S))) := by sorry

end DirectedGlobalMincut.Sampling
