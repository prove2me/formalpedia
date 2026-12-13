-- Prove2me | Theorems.hex_52.hex_48.Thm_RefractedLevy2010_Bridges_levyTripletPhaseLimit
-- name    : RefractedLevy2010.Bridges.levyTripletPhaseLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:14:17.15494+00:00
-- url     : https://prove2.me/theorems/5248469c-2351-54ff-89b8-ec9adae87f79
-- title:
--   The imaginary phase diverges under infinite small negative-jump variation
-- statement:
--   Split the compensated characteristic exponent into small and large negative jumps. Fatou yields divergence of the nonnegative small-jump part and the remaining part is bounded.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.levyTripletPhaseLimit (T : LevyKhintchineTriple) (hneg : T.levyMeasure (Ici (0 : ℝ)) = 0)
    (hinf : (∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂T.levyMeasure) = ⊤) :
    ∀ ξ > (0 : ℝ), Tendsto (fun t : ℝ =>
      ((t : ℂ)*Kyprianou.Ch01.levyTripleExponent T (ξ/t)).im) (𝓝[>] 0) atTop  := by sorry
