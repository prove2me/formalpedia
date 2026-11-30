-- Prove2me | Theorems.hex_88.hex_54.Thm_MetricTSPSublinear_claim_8_7_bad_points
-- name    : MetricTSPSublinear.claim_8_7_bad_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:49:42.59765+00:00
-- url     : https://prove2.me/theorems/8854c20c-027f-503e-98ba-f9240df2fb3a
-- title:
--   Claim 8.7: bad points have total length at most $2w(B\cap I)$, $4w(B)$ over both orientations
-- statement:
--   The length bound for bad points in the proof of **Claim 8.7** of Azarmehr–Behnezhad: "Consider the set of bad points for ports. That is, the points $x$ such that, in the event of $x$ becoming a port, the guarded segment in the direction we fixed has an overlap of at least $3r$ with $B$. Since the guarded segments have length $6r$, the set of bad points has total length at most $2w(B\cap I)$. Summing over both orientations … gives total length at most $4w(B)$."
--
--   **Setting.** Parametrize a maximal degree-two path $I$ of the core by arc length, so that it sits on the real line. Let $B\subseteq\mathbb R$ be a measurable set (the alignment segments on $I$) of length $\lambda(B)$, where $\lambda$ is Lebesgue measure, and let $L>0$ be the guard length (in the paper $L=6r$, so the overlap threshold $3r$ is $L/2$).
--
--   **Claim.**
--
--   1. (One orientation.) The set of points $x$ whose forward guard segment $[x,x+L]$ meets $B$ in length at least $L/2$ satisfies
--   $$\lambda\bigl(\{x:\ \lambda(B\cap[x,x+L])\ge L/2\}\bigr)\le 2\,\lambda(B).$$
--   2. (Both orientations.) Adding the backward segments $[x-L,x]$,
--   $$\lambda\bigl(\{x:\ \lambda(B\cap[x,x+L])\ge L/2\}\bigr)+\lambda\bigl(\{x:\ \lambda(B\cap[x-L,x])\ge L/2\}\bigr)\le 4\,\lambda(B).$$
--
--   With port density at most $3/\ell$, this gives the bound $12w(B)/\ell$ on the expected number of damaged regular cells in Claim 8.7.
--
--   **Formalization Note** Measures are `ENNReal`-valued (`MeasureTheory.volume` on $\mathbb R$), and the threshold $L/2$ enters as `ENNReal.ofReal (L / 2)`. Applying the claim to $B\cap I$ gives the paper's per-path bound.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.1.1, proof of Claim 8.7 (p.27)

import Mathlib

namespace MetricTSPSublinear

theorem claim_8_7_bad_points (B : Set ℝ) (hB : MeasurableSet B) (L : ℝ) (hL : 0 < L) :
    MeasureTheory.volume {x : ℝ | ENNReal.ofReal (L / 2) ≤ MeasureTheory.volume (B ∩ Set.Icc x (x + L))}
        ≤ 2 * MeasureTheory.volume B ∧
    MeasureTheory.volume {x : ℝ | ENNReal.ofReal (L / 2) ≤ MeasureTheory.volume (B ∩ Set.Icc x (x + L))} +
      MeasureTheory.volume {x : ℝ | ENNReal.ofReal (L / 2) ≤ MeasureTheory.volume (B ∩ Set.Icc (x - L) x)}
        ≤ 4 * MeasureTheory.volume B := by sorry

end MetricTSPSublinear
