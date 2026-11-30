-- Prove2me | Theorems.hex_d9.hex_3f.Thm_laplacian_eq_zero_of_not_mem_tsupport
-- name    : laplacian_eq_zero_of_not_mem_tsupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:21.525402+00:00
-- url     : https://prove2.me/theorems/d93fee79-8b3d-5792-8b2b-1db6ab20c175
-- title:
--   laplacian eq zero of not mem tsupport: laplacian eq zero of not mem tsupport
-- statement:
--   The laplacian eq zero of not mem tsupport construction uses the laplacian eq zero of not mem tsupport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8361-L8365
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8361-L8365

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {ψ : ℂ → ℝ}

theorem laplacian_eq_zero_of_not_mem_tsupport {z : ℂ} (hz : z ∉ tsupport ψ) :
    Laplacian.laplacian ψ z = 0 := by sorry
