-- Prove2me | Theorems.hex_bc.hex_50.Thm_GlobalTheory_T_gradedSquaredLength_upperUnitriangular_gram_eq_of_agree
-- name    : GlobalTheory.T.gradedSquaredLength_upperUnitriangular_gram_eq_of_agree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:16:56.127691+00:00
-- url     : https://prove2.me/theorems/bc504b4b-4e27-5e55-b1f1-964aa5c97fe5
-- title:
--   T: graded Squared Length upper Unitriangular gram eq of agree
-- statement:
--   The T construction uses the graded Squared Length upper Unitriangular gram eq of agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSquaredLengthUpperUnitriangularGramEqOfAgrStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSquaredLengthUpperUnitriangularGramEqOfAgrStatement.lean#L11-L12

import Mathlib
import Definitions.hex_bb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSquaredLengthUpperUnitriangularGramEqOfAgr
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_97.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSquaredLengthUpperUnitriangularGramEqOfAgrStatement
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gradedSquaredLength_upperUnitriangular_gram_eq_of_agree : ∀ (s : ℕ) (G : Matrix (Fin s) (Fin s) ℂ) (y y' : Low s → ℂ) (i : Fin s), (∀ j : Low s, j.1.2 ≤ i → y' j = y j) → grD (upU y' * G * (upU y')ᴴ) i = grD (upU y * G * (upU y)ᴴ) i := by sorry
