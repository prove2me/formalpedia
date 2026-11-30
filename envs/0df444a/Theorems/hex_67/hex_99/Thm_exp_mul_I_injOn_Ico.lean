-- Prove2me | Theorems.hex_67.hex_99.Thm_exp_mul_I_injOn_Ico
-- name    : exp_mul_I_injOn_Ico
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:35:36.183572+00:00
-- url     : https://prove2.me/theorems/6799d060-3185-5af3-ba79-d4b4221f1382
-- title:
--   exp mul I inj On Ico: exp mul I inj On Ico
-- statement:
--   `θ ↦ e^{iθ}` is injective on every half-open interval of length `2π`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6644-L6656
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6644-L6656

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory

theorem exp_mul_I_injOn_Ico (c : ℝ) :
    InjOn (fun θ : ℝ => exp (θ * I)) (Ico c (c + 2 * Real.pi)) := by sorry
