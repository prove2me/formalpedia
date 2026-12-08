-- Prove2me | Theorems.hex_4e.hex_8e.Thm_LoeffenRenaud2010_Bridges_barrier_coefficient_derivative_single_crossing
-- name    : LoeffenRenaud2010.Bridges.barrier_coefficient_derivative_single_crossing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:33:22.953629+00:00
-- url     : https://prove2.me/theorems/4e8e9b8d-bc2f-5fd1-b71c-3803234e5182
-- title:
--   The differentiated affine barrier coefficient crosses zero in one direction
-- statement:
--   Compare two points through the scale and integrated-scale secant inequalities, including zero and both signs of the logarithmic derivative.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_coefficient_derivative_single_crossing (wx wy gx gy Ix Iy kx ky α β c : ℝ)
    (hwx : 0 < wx) (hwy : 0 < wy) (hgx : 0 < gx) (hgy : 0 < gy)
    (hIx : 0 ≤ Ix) (hIy : 0 ≤ Iy) (hk : kx ≤ ky)
    (hlo : kx*(wy-wx) ≤ gy-gx) (hhi : gy-gx ≤ ky*(wy-wx))
    (hW : ky*(Iy-Ix) ≤ wy-wx)
    (hDx : 0 ≤ gx-kx*wx) (hDy : 0 ≤ gy-ky*wy)
    (hTx : gx*Ix ≤ wx^2) (hTy : gy*Iy ≤ wy^2)
    (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (hleft : α*(gx-kx*wx)-β*(wx-kx*Ix)-c*kx ≤ 0) :
    α*(gy-ky*wy)-β*(wy-ky*Iy)-c*ky ≤ 0 := by
  sorry
