-- Prove2me | Theorems.hex_5a.hex_0e.Thm_DirectedGlobalMincut_Sampling_global_one_respecting_family
-- name    : DirectedGlobalMincut.Sampling.global_one_respecting_family
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:11:50.591319+00:00
-- url     : https://prove2.me/theorems/5a0e8cb4-1505-47fd-8802-04a1297722cd
-- title:
--   Two families of $(2(m+1))^t$ arborescences 1-respect every global minimum cut
-- statement:
--   Small families of arborescences that 1-respect every global minimum cut.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices and $m$ arcs with nonnegative weights $w$, and fix a vertex $r$. Suppose every cut $S$ (nonempty, $S\ne V$) has $w(\delta^-(S))\ge\lambda$, where $\lambda\ge1$. Suppose also that $G$ has a spanning $r$-out-arborescence $T_0$ and that the reverse graph $G^{\mathrm{rev}}$ has one, $T_1$. Let $2^t\ge16n$. Then there are families $\mathcal F_0$ of spanning $r$-arborescences of $G$ and $\mathcal F_1$ of spanning $r$-arborescences of $G^{\mathrm{rev}}$, with
--   $$|\mathcal F_0|,\ |\mathcal F_1|\le(2(m+1))^t,$$
--   such that every global minimum cut $S$ (with $w(\delta^-(S))=\lambda$) is handled as follows:
--
--   1. if $r\notin S$, some $T\in\mathcal F_0$ 1-respects $S$ in $G$;
--   2. if $r\in S$, some $T\in\mathcal F_1$ 1-respects $V\setminus S$ in $G^{\mathrm{rev}}$. The arcs entering $V\setminus S$ in $G^{\mathrm{rev}}$ are exactly the arcs entering $S$ in $G$.
--
--   This is the global form of `one_respecting_family`. Following Section 2, a global minimum cut either avoids $r$, and is then a rooted minimum cut of $G$, or contains $r$, and its complement is a rooted minimum cut of the reverse graph. Each case is covered by the support of the final tree of the Theorem 1.1 sampling procedure, run on $G$ and on $G^{\mathrm{rev}}$ respectively.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (p. 2: the global minimum cut is the smaller of the rooted minimum cuts of G and of its reverse at any root r) and the proof of Theorem 1.1 (p. 3): two families of at most (2(m+1))^t arborescences (of G and of its reverse) 1-respect every global minimum cut; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_one_respecting_family {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 1 ≤ lam)
    (hcut : ∀ S, IsCut S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀)
    (T₁ : Finset (Fin m)) (hT₁ : IsTree (reverseGraph G) r T₁) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) :
    ∃ F₀ F₁ : Finset (Finset (Fin m)), F₀.card ≤ (2 * (m + 1)) ^ t ∧
      F₁.card ≤ (2 * (m + 1)) ^ t ∧ (∀ T ∈ F₀, IsTree G r T) ∧
      (∀ T ∈ F₁, IsTree (reverseGraph G) r T) ∧
      ∀ S, IsCut S → ∑ e ∈ G.enteringArcs S, w e = lam →
        (r ∉ S → ∃ T ∈ F₀, OneRespects G T S) ∧
        (r ∈ S → ∃ T ∈ F₁, OneRespects (reverseGraph G) T (Finset.univ \ S)) := by sorry

end DirectedGlobalMincut.Sampling
