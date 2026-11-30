-- Prove2me | Theorems.hex_4f.hex_69.Thm_integral_sq_weight_greenPotD_le
-- name    : integral_sq_weight_greenPotD_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:56.748338+00:00
-- url     : https://prove2.me/theorems/4f69aa5c-bf66-58d7-92ca-2e1bee3e3c13
-- title:
--   integral sq weight green Pot D le: integral sq weight green Pot D le
-- statement:
--   `L²` bound for weighted Green potentials.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L589-L625
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L589-L625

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

theorem integral_sq_weight_greenPotD_le {b : ℂ → ℝ} {B : ℝ} (hb : Measurable b)
    (hB : ∀ η ∈ ball (0 : ℂ) 1, |b η| ≤ B) {r : ℂ → ℝ} (hr : MemLp r 2 (volume.restrict (ball (0 : ℂ) 1)))
    (hrm : StronglyMeasurable r) :
    MemLp (fun x => b x * greenPotD r x) 2 (volume.restrict (ball (0 : ℂ) 1)) ∧
    ∫ x in ball (0 : ℂ) 1, (b x * greenPotD r x) ^ 2 ≤
      (B * √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const) ^ 2 *
        ∫ x in ball (0 : ℂ) 1, r x ^ 2 := by sorry
