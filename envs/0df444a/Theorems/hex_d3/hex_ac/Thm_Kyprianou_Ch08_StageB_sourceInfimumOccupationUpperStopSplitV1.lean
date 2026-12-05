-- Prove2me | Theorems.hex_d3.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceInfimumOccupationUpperStopSplitV1
-- name    : Kyprianou.Ch08.StageB.sourceInfimumOccupationUpperStopSplitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:25:46.655525+00:00
-- url     : https://prove2.me/theorems/d3ac937c-4108-5b00-bcd6-972a4122c2c8
-- title:
--   Split reflected occupation at the first strict upper exit
-- statement:
--   The unrestricted q-potential of the infimum-reflected process started below a positive barrier is the sum of its killed q-potential and the unrestricted potential started at the barrier times the discounted upper-exit weight. The killed potential is finite and supported on the closed spatial interval.
-- source:
--   Kyprianou (2006), Theorem 8.11(ii); Pistorius (2004), Theorem 1(i), auxiliary occupation decomposition.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceInfimumOccupationUpperStopSplitV1
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q x a : ℝ)
    (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x < a)
    (Vx Va : Measure ℝ) (hVx : IsResolvent P (reflectAtInf D.X x) q Vx)
    (hVa : IsResolvent P (reflectAtInf D.X a) q Va) :
    ∃ U : Measure ℝ,
      IsInfimumReflectedPotential P D.X q x a U ∧
      U Set.univ < ⊤ ∧ U (Set.Icc 0 a)ᶜ = 0 ∧
        U + (ENNReal.ofReal (∫ ω, discountedAt q (reflectedInfExit D.X x a ω) ∂P)) • Va = Vx
:= by sorry
