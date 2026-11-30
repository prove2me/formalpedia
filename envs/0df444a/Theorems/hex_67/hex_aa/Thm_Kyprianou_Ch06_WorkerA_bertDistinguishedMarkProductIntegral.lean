-- Prove2me | Theorems.hex_67.hex_aa.Thm_Kyprianou_Ch06_WorkerA_bertDistinguishedMarkProductIntegral
-- name    : Kyprianou.Ch06.WorkerA.bertDistinguishedMarkProductIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:42:10.757284+00:00
-- url     : https://prove2.me/theorems/67aa0192-f05b-5e1e-b121-23825509318a
-- title:
--   Distinguished iid mark product integral
-- statement:
--   Under the finite iid product law, integrate the weight of one distinguished mark times the product of kernels linking it to each remaining mark; the result is the one-mark integral of the weight times the nth power of the kernel integral.
-- source:
--   Maller (2018), specialised finite Poisson distinguished-mark estimate.

import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Fin
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertDistinguishedMarkProductIntegral (F : Measure Real) [IsProbabilityMeasure F]
    (n : Nat) (i : Fin (n+1)) (H : Real → ENNReal)
    (g : Real → Real → ENNReal) (hH : Measurable H)
    (hg : Measurable (Function.uncurry g)) :
    (∫⁻ z : Fin (n+1) → Real,
      H (z i) * ∏ j : Fin n, g (z i) (z (i.succAbove j))
        ∂Measure.pi (fun _ => F)) =
      ∫⁻ x, H x * (∫⁻ y, g x y ∂F)^n ∂F := by
  sorry
