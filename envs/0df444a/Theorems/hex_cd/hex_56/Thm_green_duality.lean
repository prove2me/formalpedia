-- Prove2me | Theorems.hex_cd.hex_56.Thm_green_duality
-- name    : green_duality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:41:59.619139+00:00
-- url     : https://prove2.me/theorems/cd56833c-5dd4-5f59-9003-ec50165aa044
-- title:
--   green duality: green duality
-- statement:
--   **Duality** `∫_𝔻 f · G χ = ∫_𝔻 χ · G f`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6470-L6525
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6470-L6525

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate

theorem green_duality {f χ : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball 0 1)))
    (hfm : StronglyMeasurable f) (hχ : Continuous χ) (hχs : ∀ x ∉ ball (0 : ℂ) 1, χ x = 0)
    {Mχ : ℝ} (hχb : ∀ x, |χ x| ≤ Mχ) :
    ∫ η in ball (0 : ℂ) 1, f η * (∫ ζ, diskGreen η ζ * χ ζ) =
      ∫ ζ in ball (0 : ℂ) 1, χ ζ * greenPotD f ζ := by sorry
