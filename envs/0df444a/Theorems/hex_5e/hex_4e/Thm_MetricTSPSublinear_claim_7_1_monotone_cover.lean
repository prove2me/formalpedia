-- Prove2me | Theorems.hex_5e.hex_4e.Thm_MetricTSPSublinear_claim_7_1_monotone_cover
-- name    : MetricTSPSublinear.claim_7_1_monotone_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:18.025159+00:00
-- url     : https://prove2.me/theorems/5e4e922b-ca17-5b6d-a6d0-3aa1dacb077d
-- title:
--   Claim 7.1: swapping cover values with an ancestor segment keeps the cover feasible
-- statement:
--   The first step of the proof of **Claim 7.1** of Azarmehr–Behnezhad: "we can assume that, in every cell fragment, the cover values are non-increasing going down the fragment and away from the root. Take two edge segments $e$ and $f$ such that $e$ is an ancestor of $f$. Observe that every neighbor of $f$ is also a neighbor of $e$. Therefore, if $y_f>y_e$, we can swap their values, and the resulting cover would still be feasible."
--
--   **Setting** (as in the published `claim_7_1_domination`).
--
--   1. $d$ is a distance function on the points, and $\sigma>0$ is the discretization scale.
--   2. Every point $u$ belongs to a fragment $\mathrm{frag}(u)$ and has the list $e_1(u),e_2(u),\dots$ of segments on its path up to the fragment root.
--   3. Segments $e_i(u)$ and $e_j(v)$ with $\mathrm{frag}(u)\neq\mathrm{frag}(v)$ *conflict* if $(i+j)\sigma>d(u,v)$ (rule (11)).
--   4. $y$ is a fractional cover: $y(e_i(u))+y(e_j(v))\ge1$ for every conflict.
--
--   **Claim.** Let $e,f$ be segments with $e$ an *ancestor* of $f$: whenever $f$ is the $i$-th segment above a point $u$, then $e$ is the $i'$-th segment above $u$ for some $i'>i$. If $y(e)<y(f)$, then swapping the values of $e$ and $f$,
--   $$y'=y\circ(e\ f),$$
--   again gives a fractional cover of all conflicts (11), with the same total weight $\sum_sy'(s)=\sum_sy(s)$.
--
--   Repeating the swap makes every optimal cover non-increasing along root paths. This is the normal form assumed in the paper's proof of the domination part of Claim 7.1.
--
--   **Formalization Note** Segment positions are $0$-indexed, so position $i$ is the $(i+1)$-st segment; the swap is `Equiv.swap e f`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 7.1.3, proof of Claim 7.1, first paragraph (p.24)

import Mathlib

namespace MetricTSPSublinear

theorem claim_7_1_monotone_cover {n : ℕ} (d : Fin n → Fin n → ℝ) {ι Seg : Type} [Fintype Seg] [DecidableEq Seg]
    (σ : ℝ) (hσ : 0 < σ) (frag : Fin n → ι) (path : Fin n → List Seg) (y : Seg → ℝ) (e f : Seg)
    (hanc : ∀ u (i : Fin (path u).length), (path u).get i = f →
      ∃ i' : Fin (path u).length, i < i' ∧ (path u).get i' = e)
    (hcover : ∀ u v, frag u ≠ frag v → ∀ (i : Fin (path u).length) (j : Fin (path v).length),
      d u v < ((i : ℝ) + 1 + ((j : ℝ) + 1)) * σ → 1 ≤ y ((path u).get i) + y ((path v).get j))
    (hlt : y e < y f) :
    (∀ u v, frag u ≠ frag v → ∀ (i : Fin (path u).length) (j : Fin (path v).length),
      d u v < ((i : ℝ) + 1 + ((j : ℝ) + 1)) * σ →
        1 ≤ y (Equiv.swap e f ((path u).get i)) + y (Equiv.swap e f ((path v).get j))) ∧
    ∑ s, y (Equiv.swap e f s) = ∑ s, y s := by sorry

end MetricTSPSublinear
