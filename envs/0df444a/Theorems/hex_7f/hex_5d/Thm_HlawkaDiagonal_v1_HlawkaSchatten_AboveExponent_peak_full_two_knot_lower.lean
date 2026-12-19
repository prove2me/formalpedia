-- Prove2me | Theorems.hex_7f.hex_5d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_full_two_knot_lower
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.peak_full_two_knot_lower
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T05:02:34.051838+00:00
-- url     : https://prove2.me/theorems/7f5dd7be-e7cb-52b3-8a8a-ecdf1263e7eb
-- title:
--   peak_full_two_knot_lower
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.peak_full_two_knot_lower.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainPeakFullPayment.lean; Git blob fbf5dd901a8a0aa3ccbfbe20b88647135f3f5467; source SHA-256 f41f89031542989e4332ac1cebcd15c2a6227e27f95ae5d82c8265ea0e349c7b; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_11.hex_8e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakAngularPayment
import Definitions.hex_d5.hex_af.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountClosedDomain
import Definitions.hex_64.hex_9b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountDifferentiation
import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_24.hex_cb.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorDecomposition
import Definitions.hex_b2.hex_c4.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakBonusPayment
import Definitions.hex_73.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakMixture
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_a3.hex_82.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_ddd_peak_functional_decomposition
import Theorems.hex_65.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_floor_linear_two_knot
import Theorems.hex_ef.hex_ae.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_angular_two_knot_nonneg
import Theorems.hex_7b.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_bonus_row_two_knot
import Theorems.hex_b5.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_closed_parameter
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Geometry
/-- Full original two-knot peak payment, without dropping a cap, an offset, a multiplier or a beta fence. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.peak_full_two_knot_lower {a b L0 L1 t0 t1 beta0 beta1 fee0 fee1 ell : ℝ}
    (n xyz d pairs : Fin 3 → ℝ) (E : Fin 4 → ℝ) (y : Fin 3 → Fin 4 → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hL0 : 0<L0) (hL1 : 0<L1) (hL : L0 ≤ L1)
    (hx : ∀ i,0 ≤ xyz i) (hcap0 : ∀ i,L0*xyz i ≤ 1) (hcap1 : ∀ i,L1*xyz i ≤ 1)
    (hn : ∀ i,0 ≤ n i) (hy : ∀ i j,0 ≤ y i j) (hy1 : ∀ (i : Fin 3) (j : Fin 3),y i j.succ ≤ 1)
    (ht0 : t0 ∈ Set.Icc (4/13:ℝ) (24/41)) (ht1 : t1 ∈ Set.Icc (4/13:ℝ) (24/41)) (ht : t0 ≤ t1)
    (hp0 : ∀ i,y i 0^(a*t0+b*t1)+n i*y i i.succ^(a*t0+b*t1)=pairs i)
    (hp1 : ∀ i,n (projectionNext i)*y i (projectionNext i).succ^(a*t0+b*t1)+
      n (projectionPrev i)*y i (projectionPrev i).succ^(a*t0+b*t1)=pairs i)
    (hPN : ∀ i,pairs i ≤ n (projectionNext i)+n (projectionPrev i))
    (hf0 : (L0-L1)^2/(8*min L0 L1) ≤ fee0) (hf1 : (L0-L1)^2/(8*min L0 L1) ≤ fee1)
    (hE : ∀ h,0 ≤ E h) (hell : ell ≤ a*L0+b*L1) (hell2 : ell<2)
    (hbudget : ∀ i,ell*y i 0+(2-ell)*(y i 1+y i 2+y i 3)=2)
    (hP0 : 0 ≤ ∑ i,(1-y i 0)) (hPd : 0 ≤ ∑ i,d i*(1-y i 0))
    (hbeta0 : peakDiscountBeta peakDiscountC t0 ≤ beta0)
    (hbeta1 : peakDiscountBeta peakDiscountC t1 ≤ beta1)
    (hmass : ∀ h,1 ≤ peakBonusValue (fun i => y i h) (a*t0+b*t1)
      (peakDiscountBeta peakDiscountC (a*t0+b*t1))) :
    (∑ i,pairs i)+(∑ h,E h) ≤
      a*dddPeakFunctional n xyz d E t0 L0 beta0 (fee0*dddFeeShape n xyz) y+
      b*dddPeakFunctional n xyz d E t1 L1 beta1 (fee1*dddFeeShape n xyz) y := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
