-- Prove2me | Theorems.hex_65.hex_e4.Thm_polar_mapsTo_ann
-- name    : polar_mapsTo_ann
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:57:29.847135+00:00
-- url     : https://prove2.me/theorems/65e4e89f-4165-519c-851c-e4e39c31822f
-- title:
--   polar maps To ann: polar maps To ann
-- statement:
--   The polar maps To ann construction uses the polar maps To ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2799-L2805
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2799-L2805

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}

theorem polar_mapsTo_ann {ρ δ : ℝ} (ha : 0 ≤ a) (h0 : a < ρ - δ) (h1 : ρ + δ < b) :
    MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * cexp (p.2 * I)) (Icc (ρ - δ) (ρ + δ) ×ˢ Icc 0 (2 * π))
      (annulus a b) := by sorry
