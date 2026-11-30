-- Prove2me | Theorems.hex_c4.hex_9d.Thm_dirichletEigenvalue_eq_iInf_scale
-- name    : dirichletEigenvalue_eq_iInf_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:47:01.954797+00:00
-- url     : https://prove2.me/theorems/c49d736f-0833-5557-85cd-868f877bc9f4
-- title:
--   dirichlet Eigenvalue eq i Inf scale: dirichlet Eigenvalue eq i Inf scale
-- statement:
--   **Conformal exhaustion**: `λ_j(G(𝔻)) = inf_{0<s<1} λ_j(G(s𝔻))`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3461-L3498
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3461-L3498

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric

theorem dirichletEigenvalue_eq_iInf_scale {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : Set.InjOn G (ball 0 1)) (j : ℕ) :
    dirichletEigenvalue (G '' ball 0 1) j =
      ⨅ s : Set.Ioo (0 : ℝ) 1, dirichletEigenvalue ((fun z => G (((s : ℝ) : ℂ) * z)) '' ball 0 1) j := by sorry
