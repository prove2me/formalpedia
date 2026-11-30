-- Prove2me | Theorems.hex_a9.hex_30.Thm_DirectedGlobalMincut_Sampling_one_respect_all_minimal_cuts_half
-- name    : DirectedGlobalMincut.Sampling.one_respect_all_minimal_cuts_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:41:17.152311+00:00
-- url     : https://prove2.me/theorems/a930d755-a6e1-40ba-b6ec-5d21349a2372
-- title:
--   $2n^2\le 2^t$ rounds: all minimal rooted min cuts 1-respected w.p. $\ge 1/2$
-- statement:
--   With $O(\log n)$ rounds, iterated marginal contraction 1-respects all minimal rooted minimum cuts with probability at least $1/2$.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$ and nonnegative weights $w$. Let $\kappa$ be a marginal contraction kernel for $q$: every spanning $r$-arborescence $T$ is mapped to a random spanning $r$-arborescence $T'$ with $\mathbb E[\mathbf 1_{T'}\mid T]\le(\mathbf 1_T+q)/2$. Assume $q(\delta^-(S))\le1$ for every rooted minimum cut $S$, as for the exact guess $q=w/\lambda$. Let $T_t$ be the arborescence after $t$ rounds from $T_0$. If
--   $$2n^2\le 2^t,$$
--   then
--   $$\Pr\bigl[\exists\,S\ \text{minimal rooted minimum cut with } |T_t\cap\delta^-(S)|\ne1\bigr]\le\tfrac12 .$$
--
--   This gives the concrete round count $t=\lceil 2\log_2 n\rceil+1$ for the bound $(n-1)(n-2)2^{-t}$ of `one_respect_all_minimal_cuts`. It matches the $O(\log n)$ rounds used in Theorem 1.1.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3, choice t = O(log n) contraction rounds giving constant success probability), applied to all inclusion-minimal rooted minimum cuts simultaneously; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respect_all_minimal_cuts_half {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (ht : 2 * n ^ 2 ≤ 2 ^ t) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S, IsRootedMinimum G w r S ∧ (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) ∧
          ¬ OneRespects G T S then 1 else 0) ≤ 1 / 2 := by sorry

end DirectedGlobalMincut.Sampling
