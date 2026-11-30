-- Prove2me | Theorems.hex_c1.hex_6c.Thm_GlobalTheory_Mean4O_Cauchy_rate_le
-- name    : GlobalTheory.Mean4O.Cauchy.rate_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:33.307131+00:00
-- url     : https://prove2.me/theorems/c16c925d-3cba-5706-960c-889ac21e7f96
-- title:
--   Cauchy: rate le
-- statement:
--   The Cauchy construction uses the rate le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyRegularityCauchyEstimate.lean#L125-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyRegularityCauchyEstimate.lean#L125-L149

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_83.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormula
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Cauchy

theorem GlobalTheory.Mean4O.Cauchy.rate_le (e : ℕ) {K C R : ℝ} (hK : 0 ≤ K) (hR : Real.exp 2 ≤ R) :
    2 * K / R * C + 2 * K * (C * Real.log (Real.sqrt R) ^ (e + 1) / Real.sqrt R) ≤
      4 * K * |C| * (Real.log R ^ (e + 1) / Real.sqrt R) := by sorry
