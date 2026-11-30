-- Prove2me | Theorems.hex_72.hex_20.Thm_pullback_inj
-- name    : pullback_inj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:11:43.137117+00:00
-- url     : https://prove2.me/theorems/722013d8-1908-5274-a578-787d3d10c138
-- title:
--   pullback inj: pullback inj
-- statement:
--   The pullback inj construction uses the pullback inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8510-L8517
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8510-L8517

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {Ω Ω' : Set ℂ} {Φ Ψ : ℂ → ℂ}

theorem pullback_inj (hΨmaps : MapsTo Ψ Ω' Ω) (hΦΨ : ∀ w ∈ Ω', Φ (Ψ w) = w) {u : ℂ → ℝ}
    (hu : u ∈ testFunctions Ω') (h0 : pullbackLin Ω Φ u = 0) : u = 0 := by sorry
