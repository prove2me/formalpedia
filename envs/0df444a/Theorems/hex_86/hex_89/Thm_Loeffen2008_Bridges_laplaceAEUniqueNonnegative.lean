-- Prove2me | Theorems.hex_86.hex_89.Thm_Loeffen2008_Bridges_laplaceAEUniqueNonnegative
-- name    : Loeffen2008.Bridges.laplaceAEUniqueNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:38:35.27036+00:00
-- url     : https://prove2.me/theorems/8689d043-63f5-5cc5-a06d-e6122a76c502
-- title:
--   Laplace uniqueness for nonnegative almost-everywhere measurable functions
-- statement:
--   Two nonnegative functions on the positive half-line with the same integrable Laplace transform agree almost everywhere.
-- source:
--   Loeffen (2008), Lemma 5; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Bridges.laplaceAEUniqueNonnegative (f g : ℝ → ℝ) (b : ℝ)
    (hf_ae : AEMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hg_ae : AEMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hfnonneg : ∀ x : ℝ, 0 < x → 0 ≤ f x)
    (hgnonneg : ∀ x : ℝ, 0 < x → 0 ≤ g x)
    (hlap : ∀ θ : ℝ, b < θ →
      IntegrableOn (fun x : ℝ => Real.exp (-θ * x) * f x) (Ioi 0) ∧
      IntegrableOn (fun x : ℝ => Real.exp (-θ * x) * g x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * f x =
        ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * g x) :
    f =ᵐ[volume.restrict (Ioi (0:ℝ))] g := by sorry
