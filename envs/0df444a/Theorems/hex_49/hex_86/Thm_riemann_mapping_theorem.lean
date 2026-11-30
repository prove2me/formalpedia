-- Prove2me | Theorems.hex_49.hex_86.Thm_riemann_mapping_theorem
-- name    : riemann_mapping_theorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:21.318556+00:00
-- url     : https://prove2.me/theorems/4986b682-0049-5c7f-ac39-2d90fe64805f
-- title:
--   riemann mapping theorem: riemann mapping theorem
-- statement:
--   **Riemann mapping theorem.** Every simply connected open subset `Ω ≠ ℂ` of the plane is
--   the image of the open unit disk under an injective holomorphic map. (Simple connectivity
--   includes nonemptiness.)
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2853-L2860
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2853-L2860

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set

theorem riemann_mapping_theorem (Ω : Set ℂ) (hopen : IsOpen Ω) [SimplyConnectedSpace Ω]
    (hne : Ω ≠ univ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ InjOn G (ball 0 1) ∧
      G '' ball 0 1 = Ω := by sorry
