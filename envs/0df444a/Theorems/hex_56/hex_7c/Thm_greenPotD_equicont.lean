-- Prove2me | Theorems.hex_56.hex_7c.Thm_greenPotD_equicont
-- name    : greenPotD_equicont
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:27:31.853282+00:00
-- url     : https://prove2.me/theorems/567c7ac5-20de-5fd9-8529-5cad639924f3
-- title:
--   green Pot D equicont: green Pot D equicont
-- statement:
--   Uniform equicontinuity of Green potentials of bounded subsets of `L²(𝔻)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1053-L1068
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1053-L1068

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem greenPotD_equicont {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 0 ≤ B) :
    ∃ δ > 0, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w - w₀‖ < δ → ∀ h : ℂ → ℝ, MemLp h 2 (volume.restrict (ball (0 : ℂ) 1)) →
      ∫ η in ball (0 : ℂ) 1, h η ^ 2 ≤ B ^ 2 → |greenPotD h w - greenPotD h w₀| < ε := by sorry
