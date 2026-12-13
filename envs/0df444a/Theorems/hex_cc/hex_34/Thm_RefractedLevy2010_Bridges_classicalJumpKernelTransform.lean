-- Prove2me | Theorems.hex_cc.hex_34.Thm_RefractedLevy2010_Bridges_classicalJumpKernelTransform
-- name    : RefractedLevy2010.Bridges.classicalJumpKernelTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:06:56.849668+00:00
-- url     : https://prove2.me/theorems/cc34854c-6f64-5366-867a-d1482af5f1c0
-- title:
--   Transform of the classical jump kernel from the convolution identity
-- statement:
--   The classical convolution transform is the jump transform times the scale transform. Invert the nonzero scale factor and simplify.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
noncomputable section

theorem RefractedLevy2010.Bridges.classicalJumpKernelTransform (J W F : ℝ → ℝ) (θ A B : ℝ)
    (hA : A ≠ 0)
    (hJ : IntegrableOn (fun s => Real.exp (-(θ*s))*J s) (Ioi 0))
    (hW : IntegrableOn (fun s => Real.exp (-(θ*s))*W s) (Ioi 0))
    (hF : IntegrableOn (fun s => Real.exp (-(θ*s))*F s) (Ioi 0))
    (hLW : (∫ s in Ioi (0 : ℝ), Real.exp (-(θ*s))*W s) = A⁻¹)
    (hC : ∀ x : ℝ, 0 ≤ x → (∫ s in Ioc (0 : ℝ) x, J s*W (x-s)) = B*W x-F x) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-(θ*s))*J s) =
      B - A*(∫ s in Ioi (0 : ℝ), Real.exp (-(θ*s))*F s)  := by sorry
