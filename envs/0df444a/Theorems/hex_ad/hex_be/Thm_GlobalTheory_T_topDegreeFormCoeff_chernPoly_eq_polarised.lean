-- Prove2me | Theorems.hex_ad.hex_be.Thm_GlobalTheory_T_topDegreeFormCoeff_chernPoly_eq_polarised
-- name    : GlobalTheory.T.topDegreeFormCoeff_chernPoly_eq_polarised
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:19:32.871574+00:00
-- url     : https://prove2.me/theorems/adbed95e-720a-5a44-9003-6cfa15737f71
-- title:
--   T: top Degree Form Coeff chern Poly eq polarised
-- statement:
--   The T construction uses the top Degree Form Coeff chern Poly eq polarised property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeFormCoeffChernPolyEqPolarisedStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeFormCoeffChernPolyEqPolarisedStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeFormCoeffChernPolyEqPolarised
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_18.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeFormCoeffChernPolyEqPolarisedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.topDegreeFormCoeff_chernPoly_eq_polarised : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (G : V n → Matrix r r ℂ) (v : V n), topCoeff (chernPoly G v n) = mixTop fun _ => curvAt G v := by sorry
