-- Prove2me | Theorems.hex_c3.hex_4d.Thm_DirectedGlobalMincut_Sampling_one_respect_maximal_global_cuts_rev_sharp
-- name    : DirectedGlobalMincut.Sampling.one_respect_maximal_global_cuts_rev_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:20:16.043592+00:00
-- url     : https://prove2.me/theorems/c34d041e-2b25-5404-9682-04805910c74c
-- title:
--   Reverse-graph sampling, halved bound: complements of maximal global min cuts $\ni r$
-- statement:
--   Sampling in the reverse graph 1-respects the complements of all maximal global minimum cuts containing the root, except with probability $\tfrac{(n-1)(n-2)}{2}2^{-t}$.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with nonnegative arc weights $w$ and a vertex $r$, and let $G^{\mathrm{rev}}$ be its reverse. Let $\kappa$ be a marginal contraction kernel for $q$ on the spanning $r$-arborescences of $G^{\mathrm{rev}}$: $\mathbb E[\mathbf 1_{T'}\mid T]\le(\mathbf 1_T+q)/2$. Suppose $q(\delta^-_G(S))\le1$ for every global minimum cut $S$ of $G$. Let $T_t$ be the arborescence of $G^{\mathrm{rev}}$ after $t$ rounds from $T_0$. Then
--   $$\Pr\bigl[\exists\,S\ \text{maximal global min cut of }G,\ r\in S,\ |T_t\cap\delta^-_{G^{\mathrm{rev}}}(V\setminus S)|\ne1\bigr]\le\frac{n-1}{2}(n-2)\,2^{-t}.$$
--   A global minimum cut is *maximal* if it is properly contained in no other global minimum cut.
--
--   This is the second case of Theorem 1.1, where the minimum cut contains $r$. Complementation $S\mapsto V\setminus S$ maps the global minimum cuts of $G$ bijectively onto those of $G^{\mathrm{rev}}$ and preserves weights, since $\delta^-_{G^{\mathrm{rev}}}(V\setminus S)=\delta^-_G(S)$. Maximal cuts containing $r$ become minimal cuts avoiding $r$, so the bound follows from `one_respect_minimal_global_cuts_sharp` applied to $G^{\mathrm{rev}}$. This halves `one_respect_maximal_global_cuts_rev`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: a global minimum cut containing r is handled by sampling in the reverse graph, where its complement is a rooted cut of the same weight) with a union bound over the inclusion-maximal global minimum cuts containing r; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respect_maximal_global_cuts_rev_sharp {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree (reverseGraph G) r T → ∀ T' ∈ (κ T).support, IsTree (reverseGraph G) r T')
    (hκE : ∀ T, IsTree (reverseGraph G) r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsMinimumCut G w S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree (reverseGraph G) r T₀) (t : ℕ) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S, IsMinimumCut G w S ∧ (∀ S', IsMinimumCut G w S' → S ⊆ S' → S' = S) ∧
          r ∈ S ∧ ¬ OneRespects (reverseGraph G) T (Finset.univ \ S) then 1 else 0) ≤
      ((n : ℝ) - 1) / 2 * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by sorry

end DirectedGlobalMincut.Sampling
