-- Prove2me | Theorems.hex_8a.hex_eb.Thm_PvsNP_two_nonlinear_sweeps_have_no_common_affine_chart
-- name    : PvsNP.two_nonlinear_sweeps_have_no_common_affine_chart
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:21:58.395041+00:00
-- url     : https://prove2.me/theorems/8aeb091a-fb73-587d-acd8-03955b33f91c
-- title:
--   Two sweeps on a five-cell circle have no common affine coordinates
-- statement:
--   The displayed even and odd Boolean sweeps on two rails of five cells each cannot both become affine maps under one bijection into any additive commutative group.
-- source:
--   Exact native-clock summaries and bounded algebraic response

import Mathlib

set_option autoImplicit false

theorem PvsNP.two_nonlinear_sweeps_have_no_common_affine_chart {M : Type} [AddCommGroup M] 
    (chart : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) ≃ M)
    (linear : Bool → M →+ M) (offset : Bool → M) :
    let step := fun (odd : Bool) (u : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) =>
      let nextX : Fin 5 → ZMod 2 := fun a => u.1 a + u.1 (a - 1)
      (nextX, fun a => u.2 a + (u.1 a +
        if odd then u.1 a * u.1 (a - 1) else nextX a * nextX (a - 1)))
    ¬ ∀ odd u, chart (step odd u) = linear odd (chart u) + offset odd := by sorry
