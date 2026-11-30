-- Prove2me | Theorems.hex_d9.hex_ff.Thm_holL_eq
-- name    : holL_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:24:29.272303+00:00
-- url     : https://prove2.me/theorems/d9ff294c-320f-5eab-9943-44a9d9f0d5f3
-- title:
--   hol L eq: hol L eq
-- statement:
--   `L_{r,k} = (k²/2) M_r A_r M_r^*` with `M_r = H_r R_r^*`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1239-L1242
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1239-L1242

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem holL_eq (F : ℂ → ℂ) (r : ℝ) :
    holL F k r = ((k ^ 2 / 2 : ℝ) : ℂ) •
      ((holH F k r * star (holR F k r)) * holA F k r * star (holH F k r * star (holR F k r))) := by sorry
