-- Prove2me | Theorems.hex_cc.hex_c1.Thm_FourBlockIP_FPT_lemma_1_vertices_dilated
-- name    : FourBlockIP.FPT.lemma_1_vertices_dilated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:36:32.34263+00:00
-- url     : https://prove2.me/theorems/ccc151cf-2fca-5ceb-b610-74855c602605
-- title:
--   Lemma 1 of KLL: every vertex of $k\cdot\operatorname{conv}\{z_i\}$ is some $kz_i$
-- statement:
--   Let $z_i\in\mathbb R^m$ for $i$ in a finite index set, let $P=\operatorname{conv}\{z_i\}$, and let $k\in\mathbb R$. Every extreme point (vertex) $x$ of the dilated polytope $kP$ is a dilated generator:
--
--   $$x=k\,z_{i^*}\qquad\text{for some }i^* .$$
--
--   In the proof of Lemma 1 of Koutecký–Lassota–Ligthart, the maximiser $x^*$ of $g=f-h$ has been shown to be a vertex of $kP$. This statement identifies it as $kz_{i^*}$, where $g(kz_{i^*})=f(kz_{i^*})-h(kz_{i^*})=0$, which yields inequality (3).
--
--   **Formalization Note** $kP$ is the pointwise dilation `k • convexHull ℝ (Set.range z)`; vertices are `Set.extremePoints ℝ`.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 6, proof of Lemma 1: 'Define the simplex P = conv{z_1, ..., z_ℓ} ... This contradicts that x* was a vertex of X*. Hence, x* = k·z_{i*} for some i* ∈ [ℓ]'.

import Mathlib

open scoped Pointwise

namespace FourBlockIP.FPT

theorem lemma_1_vertices_dilated {ι : Type} [Fintype ι] {m : ℕ} (z : ι → Fin m → ℝ) (k : ℝ)
    (x : Fin m → ℝ) (hx : x ∈ Set.extremePoints ℝ (k • convexHull ℝ (Set.range z))) :
    ∃ i, x = k • z i := by sorry

end FourBlockIP.FPT
