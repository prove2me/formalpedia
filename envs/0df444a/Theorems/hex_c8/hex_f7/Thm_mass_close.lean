-- Prove2me | Theorems.hex_c8.hex_f7.Thm_mass_close
-- name    : mass_close
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:23:38.698064+00:00
-- url     : https://prove2.me/theorems/c8f76d6e-155a-5510-8cf5-57d53b7e6d2c
-- title:
--   mass close: mass close
-- statement:
--   Perturbation of the weighted mass of Green potentials.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L677-L721
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L677-L721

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

theorem mass_close {b : ℂ → ℝ} {B : ℝ} (hb : Measurable b) (hB : ∀ η ∈ ball (0 : ℂ) 1, |b η| ≤ B)
    {F F' q q' : ℂ → ℝ} (hF : MemLp F 2 (volume.restrict (ball (0 : ℂ) 1))) (hF' : MemLp F' 2 (volume.restrict (ball (0 : ℂ) 1)))
    (hq : MemLp q 2 (volume.restrict (ball (0 : ℂ) 1))) (hq' : MemLp q' 2 (volume.restrict (ball (0 : ℂ) 1))) (hFm : StronglyMeasurable F)
    (hF'm : StronglyMeasurable F') (hqm : StronglyMeasurable q) (hq'm : StronglyMeasurable q')
    {A0 Bq δ : ℝ} (hA0 : 0 ≤ A0) (hBq : 0 ≤ Bq) (hδ : 0 ≤ δ)
    (hFb : ∫ x in ball (0 : ℂ) 1, F x ^ 2 ≤ A0 ^ 2) (hqb : ∫ x in ball (0 : ℂ) 1, q' x ^ 2 ≤ Bq ^ 2)
    (hd : ∫ x in ball (0 : ℂ) 1, (q x - F x) ^ 2 ≤ δ ^ 2)
    (hd' : ∫ x in ball (0 : ℂ) 1, (q' x - F' x) ^ 2 ≤ δ ^ 2) :
    |(∫ x in ball (0 : ℂ) 1, (b x * greenPotD q x) * (b x * greenPotD q' x)) -
      ∫ x in ball (0 : ℂ) 1, (b x * greenPotD F x) * (b x * greenPotD F' x)| ≤
      (B * √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const) ^ 2 * (Bq + A0) * δ := by sorry
