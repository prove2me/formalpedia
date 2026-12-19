-- Prove2me | Theorems.hex_c2.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_floor_full_two_knot_lower
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.floor_full_two_knot_lower
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:45:42.728886+00:00
-- url     : https://prove2.me/theorems/c2c4875a-db36-5626-aa12-7698d862564f
-- title:
--   floor_full_two_knot_lower
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.floor_full_two_knot_lower.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainFloorFullPayment.lean; Git blob e8b8adfb816cf428acfb7af97668b53ca9b00f25; source SHA-256 9e74381ab4f1914fe2d3a13a5f721b6166c272417ac34b0852f640445a155b16; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_24.hex_cb.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorDecomposition
import Definitions.hex_0b.hex_e1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorMixture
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
import Theorems.hex_97.hex_03.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_common_angular_offset_two_knot_nonneg
import Theorems.hex_b2.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_ddd_floor_functional_decomposition
import Theorems.hex_65.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_floor_linear_two_knot
import Theorems.hex_4c.hex_8d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_floor_plain_row_two_knot
import Theorems.hex_af.hex_d4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_affine_multiplier_order
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Geometry
/-- All actual pair forms, plain masses, fees and common offsets pay the full original floor score. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.floor_full_two_knot_lower {a b g0 g1 t0 t1 fee0 fee1 L0 L1 ell d e f : ℝ}
    (n xyz pairs : Fin 3 → ℝ) (y : Fin 3 → Fin 4 → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hg0 : 0<g0) (hg1 : 0<g1) (hg : g0 ≤ g1)
    (hx : ∀ i,0 ≤ xyz i) (hcap0 : ∀ i,g0*xyz i ≤ 1) (hcap1 : ∀ i,g1*xyz i ≤ 1)
    (hn : ∀ i,0 ≤ n i) (hy : ∀ i j,0 ≤ y i j) (hy1 : ∀ (i : Fin 3) (j : Fin 3),y i j.succ ≤ 1)
    (ht0 : 0<t0) (ht : t0 ≤ t1)
    (hp0 : ∀ i,y i 0^(a*t0+b*t1)+n i*y i i.succ^(a*t0+b*t1)=pairs i)
    (hp1 : ∀ i,n (projectionNext i)*y i (projectionNext i).succ^(a*t0+b*t1)+
      n (projectionPrev i)*y i (projectionPrev i).succ^(a*t0+b*t1)=pairs i)
    (hPN : ∀ i,pairs i ≤ n (projectionNext i)+n (projectionPrev i))
    (hf0 : (g0-g1)^2/(8*min g0 g1) ≤ fee0)
    (hf1 : (g0-g1)^2/(8*min g0 g1) ≤ fee1)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hL : L0 ≤ L1)
    (hell : ell ≤ a*L0+b*L1)
    (hbudget : ell*(∑ i,y i 0)+(2-ell)*(∑ i,(y i 1+y i 2+y i 3))=6)
    (hR : (∑ i,y i 0) ≤ ∑ i,(y i 1+y i 2+y i 3))
    (hmass2 : 1 ≤ ∑ i,y i 2^(1+(a*t0+b*t1)))
    (hmass3 : 1 ≤ ∑ i,y i 3^(1+(a*t0+b*t1))) :
    (∑ i,pairs i)+e+f ≤
      a*dddFloorFunctional n xyz d e f t0 L0 g0 (fee0*dddFeeShape n xyz) y+
      b*dddFloorFunctional n xyz d e f t1 L1 g1 (fee1*dddFeeShape n xyz) y := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
