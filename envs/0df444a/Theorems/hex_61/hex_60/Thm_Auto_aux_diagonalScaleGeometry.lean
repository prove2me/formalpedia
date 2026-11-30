-- Prove2me | Theorems.hex_61.hex_60.Thm_Auto_aux_diagonalScaleGeometry
-- name    : Auto.aux_diagonalScaleGeometry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:57:56.912252+00:00
-- url     : https://prove2.me/theorems/6160cf54-9f5c-5ac3-890b-021c94670798
-- title:
--   Auto: aux diagonal Scale Geometry
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this records the elementary relations among the two intermediate
--   scales in the proof.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8483-L8523
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8483-L8523

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_diagonalScaleGeometry {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) :
    let σ := t₀ * (Real.sqrt 2)⁻¹
    let r := Real.sqrt (t₁ ^ 2 - t₀ ^ 2)
    0 < σ ∧ σ ≤ r ∧ r ≤ t₁ ∧
      t₀ ≤ Real.sqrt 2 * σ ∧ t₁ ≤ Real.sqrt 2 * r := by sorry
