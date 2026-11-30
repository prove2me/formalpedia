-- Prove2me | Theorems.hex_80.hex_71.Thm_riemann_mapping
-- name    : riemann_mapping
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:45:33.277291+00:00
-- url     : https://prove2.me/theorems/80713011-b4f2-5d57-9455-ee7b4610ac1d
-- title:
--   riemann mapping: riemann mapping
-- statement:
--   **Riemann mapping theorem.** Every nonempty simply connected proper open subset of `ℂ` is
--   the image of the unit disk under an injective holomorphic map.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3342-L3346
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3342-L3346

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric

theorem riemann_mapping (Ω : Set ℂ) (hopen : IsOpen Ω) (hsc : SimplyConnectedSpace Ω)
    (hne : Ω ≠ Set.univ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ Set.InjOn G (ball 0 1) ∧
      G '' ball 0 1 = Ω := by sorry
