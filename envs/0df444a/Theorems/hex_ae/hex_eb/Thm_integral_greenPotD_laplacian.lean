-- Prove2me | Theorems.hex_ae.hex_eb.Thm_integral_greenPotD_laplacian
-- name    : integral_greenPotD_laplacian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:15:01.366272+00:00
-- url     : https://prove2.me/theorems/aeeb8096-718d-553d-a1cd-a494c17a3246
-- title:
--   integral green Pot D laplacian: integral green Pot D laplacian
-- statement:
--   **Weak Green representation.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L129-L196
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L129-L196

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem integral_greenPotD_laplacian {f w : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1)))
    (hfm : StronglyMeasurable f) (hw : DiskNice w) :
    ∫ x in ball (0 : ℂ) 1, greenPotD f x * Laplacian.laplacian w x =
      -∫ x in ball (0 : ℂ) 1, f x * w x := by sorry
