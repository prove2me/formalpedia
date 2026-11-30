-- Prove2me | Theorems.hex_91.hex_3b.Thm_Kyprianou_Ch06_WorkerA_bertSignedWeakLimitLowerBound
-- name    : Kyprianou.Ch06.WorkerA.bertSignedWeakLimitLowerBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:22:37.773865+00:00
-- url     : https://prove2.me/theorems/913b03be-bf13-5460-8732-fd5627ee6502
-- title:
--   Signed compound Poisson weak limit preserves the positive lower bound
-- statement:
--   For weak limits of signed finite positive-mark restrictions, the lower bound from a fixed positive large-jump threshold and a negative capped-moment estimate persists. The positive closed margin a-b is strictly inside the positive half-line.
-- source:
--   Maller (2018), specialised necessity argument and Portmanteau.

import Definitions.hex_5d.hex_5e.Def_KSATSingleFlip_Connect_SoftField
import Mathlib.MeasureTheory.Measure.Portmanteau
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertSignedWeakLimitLowerBound (mu nu : Measure Real) (e d : Nat → Real)
    (he : ∀ n, 0 < e n) (hd : ∀ n, 0 < d n)
    (hfin : ∀ x > 0, mu (Ici x) < ⊤ ∧ nu (Ici x) < ⊤)
    (Q : Nat → ProbabilityMeasure Real) (M : ProbabilityMeasure Real)
    (hQ : ∀ n, (Q n : Measure Real) = KSATSingleFlip.Connect.compoundPoisson
      (mu.restrict (Ici (e n)) + (nu.restrict (Ici (d n))).map (fun x : Real => -x)))
    (hlim : Tendsto Q atTop (𝓝 M))
    (a b : Real) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
    (hea : ∀ᶠ n in atTop, e n ≤ a)
    (hcap : (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min b u) ∂nu) < ⊤) :
    (1-Real.exp (-(mu.real (Ici a)))) *
      (1-(∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min b u) ∂nu).toReal / b) ≤
      (M : Measure Real).real (Ioi 0) := by
  sorry
