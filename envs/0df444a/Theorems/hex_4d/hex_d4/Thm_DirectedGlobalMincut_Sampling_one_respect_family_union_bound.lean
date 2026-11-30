-- Prove2me | Theorems.hex_4d.hex_d4.Thm_DirectedGlobalMincut_Sampling_one_respect_family_union_bound
-- name    : DirectedGlobalMincut.Sampling.one_respect_family_union_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:32:02.089+00:00
-- url     : https://prove2.me/theorems/4dd48800-b957-55bb-bdbb-24bfcd89e5b9
-- title:
--   $T_t$ 1-respects all cuts of a $q$-light family except w.p. $|\mathcal F|(n-2)2^{-t}$
-- statement:
--   Union bound for 1-respecting an arbitrary family of $q$-light rooted cuts.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$. Let $\kappa$ be a marginal contraction kernel for $q$: it maps every spanning $r$-arborescence $T$ to a random spanning $r$-arborescence $T'$ with $\mathbb E[\mathbf 1_{T'}\mid T]\le(\mathbf 1_T+q)/2$. Let $T_t$ be the arborescence after $t$ rounds from $T_0$. Let $\mathcal F$ be any finite family of rooted cuts with $q(\delta^-(S))\le1$ for every $S\in\mathcal F$. Then
--   $$\Pr\bigl[\exists\,S\in\mathcal F:\ |T_t\cap\delta^-(S)|\ne1\bigr]\le|\mathcal F|\,(n-2)\,2^{-t}.$$
--
--   This is the general form of the union bound used for `one_respect_all_minimal_cuts`, where $\mathcal F=\mathcal M$ and $|\mathcal M|\le n-1$. It applies to any family of rooted cuts that are light for $q$, for example the rooted minimum cuts among the singletons.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: E[X] <= q(delta^-(S)) + 2^{-t}(n-1), Pr[X=1] >= 2 - E[X]) with a union bound over an arbitrary finite family of rooted cuts with q(delta^-(S)) <= 1; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respect_family_union_bound {n m : ℕ} (G : Graph n m) (r : Fin n)
    (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ)
    (F : Finset (Finset (Fin n)))
    (hF : ∀ S ∈ F, IsRootedCut r S ∧ ∑ e ∈ G.enteringArcs S, q e ≤ 1) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S ∈ F, ¬ OneRespects G T S then 1 else 0) ≤
      (F.card : ℝ) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by sorry

end DirectedGlobalMincut.Sampling
