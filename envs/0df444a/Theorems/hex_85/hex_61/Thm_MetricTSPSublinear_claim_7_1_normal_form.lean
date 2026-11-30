-- Prove2me | Theorems.hex_85.hex_61.Thm_MetricTSPSublinear_claim_7_1_normal_form
-- name    : MetricTSPSublinear.claim_7_1_normal_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:09:57.891582+00:00
-- url     : https://prove2.me/theorems/8561df7e-c24e-53a7-a6a6-846494458a3c
-- title:
--   Claim 7.1: the cover can be taken non-increasing down the fragments
-- statement:
--   The normal form of the cover in the proof of **Claim 7.1** of Azarmehr–Behnezhad: "we can assume that, in every cell fragment, the cover values are non-increasing going down the fragment and away from the root … if $y_f>y_e$, we can swap their values, and the resulting cover would still be feasible. Repeating this gives a cover of the same total weight with non-increasing values down the fragments."
--
--   **Setting** (as in the published `claim_7_1_monotone_cover`).
--
--   1. $d$ is a distance function on the points, and $\sigma>0$ is the discretization scale.
--   2. Every point $u$ belongs to a fragment $\mathrm{frag}(u)$ and has the list $e_1(u),e_2(u),\dots$ of segments on its path up to the fragment root.
--   3. Segments $e_i(u)$ and $e_j(v)$ with $\mathrm{frag}(u)\ne\mathrm{frag}(v)$ conflict if $(i+j)\sigma>d(u,v)$ (rule (11)).
--   4. $y$ is a fractional cover of all conflicts.
--   5. $\mathrm{anc}(e,f)$ ("$e$ is an ancestor of $f$") is a relation on segments with two properties. First, whenever $f$ is the $i$-th segment above a point $u$, $e$ is the $i'$-th segment above $u$ for some $i'>i$. Second, there is a height $\mathrm{rk}$ with $\mathrm{rk}(f)<\mathrm{rk}(e)$ whenever $\mathrm{anc}(e,f)$.
--
--   **Claim.** There is a permutation $\pi$ of the segments such that $y'=y\circ\pi$:
--
--   1. is again a fractional cover of all conflicts (11);
--   2. has the same total weight, $\sum_sy'(s)=\sum_sy(s)$;
--   3. is non-increasing down the fragments: $y'(f)\le y'(e)$ whenever $e$ is an ancestor of $f$.
--
--   The paper's proof of Claim 7.1 starts from this normal form. Combined with half-integrality (`half_integral_cover`), the values along a root path occur in the order $1,\frac12,0$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 7.1.3, proof of Claim 7.1, first paragraph (p.24)

import Mathlib

namespace MetricTSPSublinear

theorem claim_7_1_normal_form {n : ℕ} (d : Fin n → Fin n → ℝ) {ι Seg : Type} [Fintype Seg] [DecidableEq Seg]
    (σ : ℝ) (hσ : 0 < σ) (frag : Fin n → ι) (path : Fin n → List Seg) (y : Seg → ℝ)
    (anc : Seg → Seg → Prop) (rk : Seg → ℕ) (hrk : ∀ e f, anc e f → rk f < rk e)
    (hanc : ∀ e f, anc e f → ∀ u (i : Fin (path u).length), (path u).get i = f →
      ∃ i' : Fin (path u).length, i < i' ∧ (path u).get i' = e)
    (hcover : ∀ u v, frag u ≠ frag v → ∀ (i : Fin (path u).length) (j : Fin (path v).length),
      d u v < ((i : ℝ) + 1 + ((j : ℝ) + 1)) * σ → 1 ≤ y ((path u).get i) + y ((path v).get j)) :
    ∃ π : Equiv.Perm Seg,
      (∀ u v, frag u ≠ frag v → ∀ (i : Fin (path u).length) (j : Fin (path v).length),
        d u v < ((i : ℝ) + 1 + ((j : ℝ) + 1)) * σ → 1 ≤ y (π ((path u).get i)) + y (π ((path v).get j))) ∧
      ∑ s, y (π s) = ∑ s, y s ∧ ∀ e f, anc e f → y (π f) ≤ y (π e) := by sorry

end MetricTSPSublinear
