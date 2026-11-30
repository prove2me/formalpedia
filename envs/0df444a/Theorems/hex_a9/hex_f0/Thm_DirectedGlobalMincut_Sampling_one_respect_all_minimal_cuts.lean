-- Prove2me | Theorems.hex_a9.hex_f0.Thm_DirectedGlobalMincut_Sampling_one_respect_all_minimal_cuts
-- name    : DirectedGlobalMincut.Sampling.one_respect_all_minimal_cuts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:10:07.218852+00:00
-- url     : https://prove2.me/theorems/a9f0c579-d5be-40f6-81ac-c6e0aa992cd6
-- title:
--   $T_t$ 1-respects all minimal rooted min cuts except with probability $(n-1)(n-2)2^{-t}$
-- statement:
--   Iterated marginal contraction 1-respects all minimal rooted minimum cuts simultaneously.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$ and nonnegative weights $w$. Let $\kappa$ be a marginal contraction kernel for a vector $q$: it maps every spanning $r$-arborescence $T$ to a random spanning $r$-arborescence $T'$ with $\mathbb E[\mathbf 1_{T'}\mid T]\le(\mathbf 1_T+q)/2$. Suppose $q(\delta^-(S))\le1$ for every rooted minimum cut $S$; this holds for $q=w/\lambda$, the exact guess. Let $T_t$ be the arborescence after $t$ rounds from $T_0$. Then
--   $$\Pr\bigl[\exists\,S\ \text{minimal rooted minimum cut with } |T_t\cap\delta^-(S)|\neq1\bigr]\le(n-1)(n-2)\,2^{-t}.$$
--   Here a rooted minimum cut is *minimal* if it properly contains no other rooted minimum cut.
--
--   There are at most $n-1$ minimal rooted minimum cuts (`minimal_rooted_min_cuts_disjoint`), and each fails to be 1-respected with probability at most $2^{-t}(n-2)$ (`one_respect_exact_guess`, from the computation in the proof of Theorem 1.1). A union bound gives the claim. With $t=\lceil2\log_2n\rceil+1$ rounds, $T_t$ 1-respects every minimal rooted minimum cut at once with probability at least $1/2$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: E[X] <= q(delta^-(S*)) + 2^{-t}(n-1), Pr[X=1] >= 2 - E[X]) combined with a union bound over the at most n-1 inclusion-minimal rooted minimum cuts; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respect_all_minimal_cuts {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S, IsRootedMinimum G w r S ∧ (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) ∧
          ¬ OneRespects G T S then 1 else 0) ≤
      ((n : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by sorry

end DirectedGlobalMincut.Sampling
