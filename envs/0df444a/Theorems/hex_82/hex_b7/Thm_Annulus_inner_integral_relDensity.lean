-- Prove2me | Theorems.hex_82.hex_b7.Thm_Annulus_inner_integral_relDensity
-- name    : Annulus.inner_integral_relDensity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:03:04.309815+00:00
-- url     : https://prove2.me/theorems/82b700a2-0bb0-5984-a87a-2a12edeb870a
-- title:
--   Annulus: inner integral rel Density
-- statement:
--   The Annulus construction uses the inner integral rel Density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean#L105-L183
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean#L105-L183

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.inner_integral_relDensity (t : ℝ) :
    ∫⁻ s, ENNReal.ofReal (1 / (2 * π * √(1 - (t ^ 2 + s ^ 2)))) =
      (Ioo (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (1 / 2)) t := by sorry
