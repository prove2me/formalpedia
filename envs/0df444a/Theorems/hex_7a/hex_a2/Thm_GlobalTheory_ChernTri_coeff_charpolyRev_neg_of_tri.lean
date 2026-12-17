-- Prove2me | Theorems.hex_7a.hex_a2.Thm_GlobalTheory_ChernTri_coeff_charpolyRev_neg_of_tri
-- name    : GlobalTheory.ChernTri.coeff_charpolyRev_neg_of_tri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:05:53.206699+00:00
-- url     : https://prove2.me/theorems/7aa2e501-46bb-5b67-ba98-2b16ef44571d
-- title:
--   Chern Tri: coeff charpoly Rev neg of tri
-- statement:
--   The Chern Tri construction uses the coeff charpoly Rev neg of tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormTriangularEqEsymmFirstChernForms.lean#L14-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormTriangularEqEsymmFirstChernForms.lean#L14-L32

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_aa.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureLowerTriangularPositiveDiagonalStatement
import Definitions.hex_42.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormTriangularEqEsymmFirstChernForms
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
open GlobalTheory GlobalTheory.ChernTri

theorem GlobalTheory.ChernTri.coeff_charpolyRev_neg_of_tri {R : Type} [CommRing R] {s : ℕ} (F : Matrix (Fin s) (Fin s) R)
    (h : ∀ i j, j < i → F i j = 0) (k : ℕ) :
    (Matrix.charpolyRev (-F)).coeff k = ∑ t ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ t, F i i := by sorry
