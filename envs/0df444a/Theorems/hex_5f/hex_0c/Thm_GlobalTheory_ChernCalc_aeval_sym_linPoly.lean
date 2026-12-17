-- Prove2me | Theorems.hex_5f.hex_0c.Thm_GlobalTheory_ChernCalc_aeval_sym_linPoly
-- name    : GlobalTheory.ChernCalc.aeval_sym_linPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:12:12.946041+00:00
-- url     : https://prove2.me/theorems/5f0c092e-3fc8-5a9c-9229-f30739faf7db
-- title:
--   Chern Calc: aeval sym lin Poly
-- statement:
--   The Chern Calc construction uses the aeval sym lin Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDensityHermitianFormsEqZeroOffDegree.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDensityHermitianFormsEqZeroOffDegree.lean#L19-L20

import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityComplexFormAevalDzWedgeDzbarStatement
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDensityHermitianFormsEqZeroOffDegree
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym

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
open GlobalTheory GlobalTheory.ChernCalc

theorem GlobalTheory.ChernCalc.aeval_sym_linPoly {n : ℕ} (α : V n → V n → ℂ) : aeval sym (linPoly α) = ofValues α := by sorry
