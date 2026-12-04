-- Prove2me | Theorems.hex_ad.hex_df.Thm_compoundPoissonTailRatioFromConvolutionEnvelopeV1
-- name    : compoundPoissonTailRatioFromConvolutionEnvelopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:18:45.286478+00:00
-- url     : https://prove2.me/theorems/addfa64e-fec4-5729-acae-a1dbae22fca2
-- title:
--   Compound Poisson tail ratio from a convolution envelope
-- statement:
--   Given the exact compound Poisson series and an exponential convolution envelope, the compound Poisson tail is asymptotic to the Poisson rate times the jump-law tail.
-- source:
--   Kyprianou Chapter 7, Lemma 7.15, marked regeneration

import Mathlib
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
import Theorems.hex_fb.hex_78.Thm_Kyprianou_Ch07_kestenOnefoldTailRatio

open Filter
open scoped Topology
set_option autoImplicit false


open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal Topology

theorem compoundPoissonTailRatioFromConvolutionEnvelopeV1
    (G : Measure Real) [IsProbabilityMeasure G] (M : Measure Real)
    (lam C B : Real) (hLam : 0 < lam) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hPos : ∀ x : Real, 0 < x → 0 < G (Set.Ioi x))
    (hConv : ∀ n : Nat, 2 ≤ n → Tendsto (fun x : Real =>
      ((convolutionPower G n) (Set.Ioi x)).toReal /
      ((n : Real) * (G (Set.Ioi x)).toReal)) atTop (nhds (1 : Real)))
    (hEnvelope : ∀ n : Nat, 1 ≤ n → ∀ x : Real, 0 < x →
       ((convolutionPower G n) (Set.Ioi x)).toReal / (G (Set.Ioi x)).toReal ≤ C * B^n)
    (hSeries : ∀ x : Real, 0 < x → (M (Set.Ioi x)).toReal =
      Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) *
        ((convolutionPower G (n+1)) (Set.Ioi x)).toReal) :
    Tendsto (fun x : Real => (M (Set.Ioi x)).toReal /
      (lam * (G (Set.Ioi x)).toReal)) atTop (nhds (1 : Real)) := by sorry
