-- Prove2me | Theorems.hex_5e.hex_d0.Thm_weak_dirichlet_regularity
-- name    : weak_dirichlet_regularity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:31:06.528138+00:00
-- url     : https://prove2.me/theorems/5ed0c23c-154b-5623-aed5-f706801aecee
-- title:
--   weak dirichlet regularity: weak dirichlet regularity
-- statement:
--   **Regularity of weak Dirichlet solutions.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1714-L1722
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1714-L1722

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem weak_dirichlet_regularity (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hDU : closedBall (0 : ℂ) r ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (u : ℂ → ℝ) (hu : MemLp u 2 (volume.restrict (F '' ball 0 r)))
    (hw : WeakDirichletHelmholtz F r k u) :
    ∃ (V : Set ℂ) (φ : ℂ → ℝ), IsOpen V ∧ F '' closedBall 0 r ⊆ V ∧ ContDiffOn ℝ 1 φ V ∧
      ContDiffOn ℝ 2 φ (F '' ball 0 r) ∧
      (∀ z ∈ F '' ball 0 r, Laplacian.laplacian φ z + k ^ 2 * φ z = 0) ∧
      (∀ z ∈ F '' sphere 0 r, φ z = 0) ∧ u =ᵐ[volume.restrict (F '' ball 0 r)] φ := by sorry
