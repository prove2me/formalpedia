-- Prove2me | Theorems.hex_4e.hex_a3.Thm_GlobalTheory_ChernTopDens_topCoeff_aeval_C_mul_X
-- name    : GlobalTheory.ChernTopDens.topCoeff_aeval_C_mul_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:12:25.818063+00:00
-- url     : https://prove2.me/theorems/4ea325c0-46c1-54ad-880d-cf65c44c6e82
-- title:
--   Chern Top Dens: top Coeff aeval C mul X
-- statement:
--   The Chern Top Dens construction uses the top Coeff aeval C mul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDensityChernPolynomialReEqChernPolyTopDensity.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDensityChernPolynomialReEqChernPolyTopDensity.lean#L68-L77

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityComplexFormAevalDzWedgeDzbarStatement
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDensityChernPolynomialReEqChernPolyTopDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
open GlobalTheory GlobalTheory.ChernTopDens
variable {n : ℕ}

theorem GlobalTheory.ChernTopDens.topCoeff_aeval_C_mul_X (c : ℂ) (Q : MvPolynomial (Fin n × Fin n) ℂ) :
    topCoeff (aeval (fun y => C c * X y) Q) = c ^ n * topCoeff Q := by sorry
