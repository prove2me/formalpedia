-- Prove2me | Theorems.hex_bf.hex_a0.Thm_exists_sep_radius_Ioo
-- name    : exists_sep_radius_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:40.948836+00:00
-- url     : https://prove2.me/theorems/bfa08d57-eec8-50a4-9559-03c11c389cc6
-- title:
--   exists sep radius Ioo: exists sep radius Ioo
-- statement:
--   Disjoint closed windows inside an open interval around finitely many points.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6705-L6728
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6705-L6728

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory

theorem exists_sep_radius_Ioo {s : Finset ℝ} {a b : ℝ} (hs : ↑s ⊆ Ioo a b) :
    ∃ h₀ > 0, (∀ t ∈ s, Icc (t - h₀) (t + h₀) ⊆ Ioo a b) ∧
      ∀ t ∈ s, ∀ t' ∈ s, t ≠ t' → 2 * h₀ < |t - t'| := by sorry
