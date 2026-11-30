-- Prove2me | Theorems.hex_7f.hex_4f.Thm_disk_weak_regularity
-- name    : disk_weak_regularity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:19.889696+00:00
-- url     : https://prove2.me/theorems/7f4ff59c-0805-4b91-b5d0-d493d7e40737
-- title:
--   disk weak regularity: disk weak regularity
-- statement:
--   **Regularity of weak Dirichlet solutions on the disk.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6591-L6681
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6591-L6681

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate

theorem disk_weak_regularity {ρw : ℂ → ℝ} (hρ : ContDiffOn ℝ 1 ρw (ball 0 1)) {Mρ : ℝ}
    (hρb : ∀ z ∈ ball (0 : ℂ) 1, |ρw z| ≤ Mρ) {k : ℝ} {v : ℂ → ℝ}
    (hv : MemLp v 2 (volume.restrict (ball 0 1))) (hw : DiskWeak ρw k v) :
    ∃ Φ : ℂ → ℝ, ContDiff ℝ 1 Φ ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ContDiffAt ℝ 2 Φ z ∧ Laplacian.laplacian Φ z + k ^ 2 * ρw z * Φ z = 0) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, Φ z = 0) ∧ v =ᵐ[volume.restrict (ball 0 1)] Φ := by sorry
