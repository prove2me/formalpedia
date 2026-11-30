-- Prove2me | Theorems.hex_83.hex_a8.Thm_OAI_GaussianPropeller_FourAlgebra_quartic_positive
-- name    : OAI.GaussianPropeller.FourAlgebra.quartic_positive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T07:20:26.376278+00:00
-- url     : https://prove2.me/theorems/83a830e1-0548-488f-b8f7-d8ed89a14875
-- title:
--   Positivity of an even quartic on an interval
-- statement:
--   Let $0\le t\le L$ with $L>0$, and let $f(s)=c_0+c_1s+c_2s^2+c_4s^4$ with $c_4\ge0$, $c_0>0$, $f(L)>0$ and $c_2+3c_4L^2\le0$. Then
--   $$
--   f(t)>0 .
--   $$
--
--   A quartic of this shape lies above the chord joining its values at $0$ and $L$, so positivity at the endpoints suffices.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/GaussianPropeller/FourAlgebra.lean#L38-L55

import Mathlib
import Definitions.hex_46.hex_44.Def_GaussianPropeller
import Definitions.hex_e2.hex_23.Def_OAI_Probability_GaussianPropeller_Moments
import Definitions.hex_0a.hex_25.Def_OAI_Probability_GaussianPropeller_Dual
import Definitions.hex_2c.hex_51.Def_OAI_Probability_GaussianPropeller_Deletion
import Definitions.hex_59.hex_fd.Def_OAI_Probability_GaussianPropeller_Translation
import Definitions.hex_0d.hex_f3.Def_OAI_Probability_GaussianPropeller_HeatConvolution
import Definitions.hex_df.hex_70.Def_OAI_Probability_GaussianPropeller_Quantile
import Definitions.hex_3f.hex_99.Def_OAI_Probability_GaussianPropeller_QuantileCalculus
import Definitions.hex_dd.hex_04.Def_OAI_Probability_GaussianPropeller_HeatMaximum
import Definitions.hex_a7.hex_3f.Def_OAI_Probability_GaussianPropeller_SmoothedConcavity
import Definitions.hex_22.hex_d5.Def_OAI_Probability_GaussianPropeller_SoftMinimum
import Definitions.hex_8d.hex_80.Def_OAI_Probability_GaussianPropeller_ConeConcavity
import Definitions.hex_b3.hex_22.Def_OAI_Probability_GaussianPropeller_OneCell
import Definitions.hex_ee.hex_fc.Def_OAI_Probability_GaussianPropeller_Mills
import Definitions.hex_b7.hex_ac.Def_OAI_Probability_GaussianPropeller_Taylor
import Definitions.hex_34.hex_1c.Def_OAI_Probability_GaussianPropeller_ProbabilityBounds
import Definitions.hex_4a.hex_f2.Def_OAI_Probability_GaussianPropeller_Attainment
import Definitions.hex_7e.hex_a1.Def_OAI_Probability_GaussianPropeller_PairIntegral
import Definitions.hex_18.hex_d7.Def_OAI_Probability_GaussianPropeller_ResidualBounds
import Definitions.hex_16.hex_62.Def_OAI_Probability_GaussianPropeller_Polar
import Definitions.hex_e6.hex_9c.Def_OAI_Probability_GaussianPropeller_CapIntegral
import Definitions.hex_83.hex_37.Def_OAI_Probability_GaussianPropeller_Coordinates
import Definitions.hex_6c.hex_92.Def_OAI_Probability_GaussianPropeller_CapBounds
import Definitions.hex_a3.hex_58.Def_OAI_Probability_GaussianPropeller_CapNumeric
import Definitions.hex_4a.hex_67.Def_OAI_Probability_GaussianPropeller_Geometry
import Definitions.hex_7d.hex_53.Def_OAI_Probability_GaussianPropeller_QuarticCertificates
import Definitions.hex_76.hex_a0.Def_OAI_Probability_GaussianPropeller_CapCertificates

open OAI OAI.GaussianPropeller
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
open scoped RealInnerProductSpace

theorem OAI.GaussianPropeller.FourAlgebra.quartic_positive {t L c₀ c₁ c₂ c₄:ℝ} (ht:0≤t) (htL:t≤L) (hL:0<L)
    (hc₄:0≤c₄) (hconc:c₂+3*c₄*L^2≤0) (hc₀:0<c₀)
    (hend:0<c₀+c₁*L+c₂*L^2+c₄*L^4) : 0<c₀+c₁*t+c₂*t^2+c₄*t^4 := by sorry
