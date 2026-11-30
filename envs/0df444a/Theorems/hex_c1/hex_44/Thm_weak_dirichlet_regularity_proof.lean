-- Prove2me | Theorems.hex_c1.hex_44.Thm_weak_dirichlet_regularity_proof
-- name    : weak_dirichlet_regularity_proof
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:04.050277+00:00
-- url     : https://prove2.me/theorems/c1449b60-dee1-55d2-b893-a0d9a2a5b573
-- title:
--   weak dirichlet regularity proof: weak dirichlet regularity proof
-- statement:
--   **Regularity of weak Dirichlet solutions** (proof of `weak_dirichlet_regularity`).
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7428-L7472
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7428-L7472

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem weak_dirichlet_regularity_proof (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) {r : ℝ}
    (hr : 0 < r) (hDU : closedBall (0 : ℂ) r ⊆ U) (hF : DifferentiableOn ℂ F U)
    (hinj : InjOn F U) {k : ℝ} (u : ℂ → ℝ) (hu : MemLp u 2 (volume.restrict (F '' ball 0 r)))
    (hw : WeakDirichletHelmholtz F r k u) :
    ∃ (V : Set ℂ) (φ : ℂ → ℝ), IsOpen V ∧ F '' closedBall 0 r ⊆ V ∧ ContDiffOn ℝ 1 φ V ∧
      ContDiffOn ℝ 2 φ (F '' ball 0 r) ∧
      (∀ z ∈ F '' ball 0 r, Laplacian.laplacian φ z + k ^ 2 * φ z = 0) ∧
      (∀ z ∈ F '' sphere 0 r, φ z = 0) ∧ u =ᵐ[volume.restrict (F '' ball 0 r)] φ := by sorry
