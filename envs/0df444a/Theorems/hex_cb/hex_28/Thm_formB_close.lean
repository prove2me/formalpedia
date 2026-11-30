-- Prove2me | Theorems.hex_cb.hex_28.Thm_formB_close
-- name    : formB_close
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:23:33.359134+00:00
-- url     : https://prove2.me/theorems/cb28bed7-66ff-5ce9-92d6-a72bc5bbe32d
-- title:
--   form B close: form B close
-- statement:
--   Perturbation of the Green form.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L630-L674
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L630-L674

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

theorem formB_close {F F' q q' : ℂ → ℝ} (hF : MemLp F 2 (volume.restrict (ball (0 : ℂ) 1))) (hF' : MemLp F' 2 (volume.restrict (ball (0 : ℂ) 1)))
    (hq : MemLp q 2 (volume.restrict (ball (0 : ℂ) 1))) (hq' : MemLp q' 2 (volume.restrict (ball (0 : ℂ) 1))) (hFm : StronglyMeasurable F)
    (hqm : StronglyMeasurable q) {A0 Bq δ : ℝ} (hA0 : 0 ≤ A0) (hBq : 0 ≤ Bq) (hδ : 0 ≤ δ)
    (hFb : ∫ x in ball (0 : ℂ) 1, F' x ^ 2 ≤ A0 ^ 2) (hqb : ∫ x in ball (0 : ℂ) 1, q x ^ 2 ≤ Bq ^ 2)
    (hd : ∫ x in ball (0 : ℂ) 1, (q x - F x) ^ 2 ≤ δ ^ 2)
    (hd' : ∫ x in ball (0 : ℂ) 1, (q' x - F' x) ^ 2 ≤ δ ^ 2) :
    |formB q' q - formB F' F| ≤
      √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const * (Bq + A0) * δ := by sorry
