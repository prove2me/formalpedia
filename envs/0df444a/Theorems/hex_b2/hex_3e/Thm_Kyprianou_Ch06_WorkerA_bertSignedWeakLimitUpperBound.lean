-- Prove2me | Theorems.hex_b2.hex_3e.Thm_Kyprianou_Ch06_WorkerA_bertSignedWeakLimitUpperBound
-- name    : Kyprianou.Ch06.WorkerA.bertSignedWeakLimitUpperBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:22:55.789044+00:00
-- url     : https://prove2.me/theorems/b23e5712-a9fd-5046-b3c5-b590b7e8f21f
-- title:
--   Signed compound Poisson weak limit preserves exponential suppression
-- statement:
--   A uniform capped-moment suppression inequality for finite signed restrictions implies the same exponential upper probability bound for their weak limit on the strict positive half-line.
-- source:
--   Maller (2018), specialised sufficiency argument and Portmanteau.

import Definitions.hex_5d.hex_5e.Def_KSATSingleFlip_Connect_SoftField
import Mathlib.MeasureTheory.Measure.Portmanteau
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertSignedWeakLimitUpperBound (mu nu : Measure Real) (e d : Nat → Real)
    (he : ∀ n, 0 < e n) (hd : ∀ n, 0 < d n)
    (hfin : ∀ x > 0, mu (Ici x) < ⊤ ∧ nu (Ici x) < ⊤)
    (Q : Nat → ProbabilityMeasure Real) (M : ProbabilityMeasure Real)
    (hQ : ∀ n, (Q n : Measure Real) = KSATSingleFlip.Connect.compoundPoisson
      (mu.restrict (Ici (e n)) + (nu.restrict (Ici (d n))).map (fun x : Real => -x)))
    (hlim : Tendsto Q atTop (𝓝 M))
    (B : Real → Real)
    (hB : ∀ᶠ n in atTop, ∀ᵐ x ∂mu.restrict (Ici (e n)),
      (Real.exp 1 - 1) * (∫⁻ u in Ici (e n), ENNReal.ofReal (min x u) ∂mu).toReal -
      (1-Real.exp (-1)) * (∫⁻ u in Ici (d n), ENNReal.ofReal (min x u) ∂nu).toReal ≤ -B x*x) :
    (M : Measure Real) (Ioi 0) ≤
      ∫⁻ x in Ioi (0 : Real), ENNReal.ofReal (Real.exp 1 * Real.exp (-B x)) ∂mu := by
  sorry
