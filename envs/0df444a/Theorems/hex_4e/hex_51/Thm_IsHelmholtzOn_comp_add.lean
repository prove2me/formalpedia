-- Prove2me | Theorems.hex_4e.hex_51.Thm_IsHelmholtzOn_comp_add
-- name    : IsHelmholtzOn.comp_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:57:54.898658+00:00
-- url     : https://prove2.me/theorems/4e5100d1-4365-5867-ae9c-c860cc840185
-- title:
--   Is Helmholtz On: comp add
-- statement:
--   Translation invariance of the Helmholtz equation.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2979-L2985
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2979-L2985

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem IsHelmholtzOn.comp_add {k : ℝ} {u : ℂ → ℂ} {Ω : Set ℂ} (h : IsHelmholtzOn k u Ω) (c : ℂ) :
    IsHelmholtzOn k (fun z => u (c + z)) ((fun z => c + z) ⁻¹' Ω) := by sorry
