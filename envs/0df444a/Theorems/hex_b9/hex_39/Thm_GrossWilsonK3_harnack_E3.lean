-- Prove2me | Theorems.hex_b9.hex_39.Thm_GrossWilsonK3_harnack_E3
-- name    : GrossWilsonK3.harnack_E3
-- status  : Proved
-- author  : @sideart314
-- created : 2026-12-01T04:28:00.073438+00:00
-- url     : https://prove2.me/theorems/b93933aa-5765-505c-adad-2d6f9303cedb
-- title:
--   Harnack's inequality for positive harmonic functions on a ball in $\mathbb{R}^3$
-- statement:
--   Let $V$ be a harmonic function on the open ball $B(c,R)\subset\mathbb{R}^3$ with $V>0$ on the ball. Then for every $x\in B(c,R)$, writing $d=|x-c|$,
--
--   $$\frac{R(R-d)}{(R+d)^2}\,V(c)\;\le\;V(x)\;\le\;\frac{R(R+d)}{(R-d)^2}\,V(c).$$
--
--   This is the sharp Harnack inequality in dimension $n=3$ (the general form has $R^{n-2}(R\mp d)/(R\pm d)^{n-1}$). It is the form used by Gross and Wilson in the proof of their Proposition 2.8.
-- source:
--   D. Gilbarg and N. S. Trudinger, Elliptic Partial Differential Equations of Second Order, Problem 2.6, p. 29 (as cited in Gross–Wilson, Large complex structure limits of K3 surfaces, arXiv:math/0008018v3, proof of Proposition 2.8)

import Mathlib

open Metric

namespace GrossWilsonK3

theorem harnack_E3 (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (hR : 0 < R)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hV : InnerProductSpace.HarmonicOnNhd V (ball c R))
    (hpos : ∀ x ∈ ball c R, 0 < V x) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ ball c R) :
    R * (R - dist x c) / (R + dist x c) ^ 2 * V c ≤ V x ∧
      V x ≤ R * (R + dist x c) / (R - dist x c) ^ 2 * V c := by
  sorry

end GrossWilsonK3
