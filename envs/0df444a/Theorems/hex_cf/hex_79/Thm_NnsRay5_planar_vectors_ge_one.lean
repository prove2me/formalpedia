-- Prove2me | Theorems.hex_cf.hex_79.Thm_NnsRay5_planar_vectors_ge_one
-- name    : NnsRay5.planar_vectors_ge_one
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T08:52:34.13725+00:00
-- url     : https://prove2.me/theorems/cf79f62e-135e-5319-8dc9-65387385d731
-- title:
--   Five planar vectors with nonnegative pairwise products and norm at least sqrt 2 force t >= 1
-- statement:
--   Let $z_i=(a_i,c_i)\in\mathbb R^2$, $i=1..5$, with $\langle z_i,z_j\rangle\ge0$ for $i\ne j$, $|z_i|^2\ge2$, $\sum a_i^2=5+t$, $\sum c_i^2=5$, $\sum a_ic_i=0$, $t\ge0$. Then $t\ge1$. Proof sketch: rotate so all $z_i=(x_i,y_i)$ lie in the first quadrant; with $X=\sum x^2,Y=\sum y^2,W=\sum xy$ one has $t^2=(X-Y)^2+4W^2$ and $X+Y=10+t$. Let $S=\{x_i\ge y_i\}$ (wlog $|S|\ge3$) and $\mu=\sum_S y_i^2$; then $X-Y\ge 2-t-2\mu$ and $W\ge\sqrt\mu$, giving $t^2\ge(2-t-2\mu)^2+4\mu\ge 3-2t$, so $t\ge1$.
-- source:
--   child lemma of AirrW2NonnegSpectra.sym_ray_threshold_ge_one

import Mathlib

theorem NnsRay5.planar_vectors_ge_one (t : ℝ) (ht : 0 ≤ t) (a c : Fin 5 → ℝ)
    (h1 : ∑ i, a i ^ 2 = 5 + t) (h2 : ∑ i, c i ^ 2 = 5) (h3 : ∑ i, a i * c i = 0)
    (hnn : ∀ i j, i ≠ j → 0 ≤ a i * a j + c i * c j) (hd : ∀ i, 2 ≤ a i ^ 2 + c i ^ 2) :
    1 ≤ t := by sorry
