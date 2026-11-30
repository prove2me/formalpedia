-- Prove2me | Theorems.hex_6c.hex_2c.Thm_GlobalTheory_interp_weight_mul_rpow_le_inv
-- name    : GlobalTheory.interp_weight_mul_rpow_le_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:35:18.229653+00:00
-- url     : https://prove2.me/theorems/6c2c63ab-5e43-5292-89a2-758077a8a752
-- title:
--   Global Theory: interp weight mul rpow le inv
-- statement:
--   The Global Theory construction uses the interp weight mul rpow le inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvexCombinationMetricSandwich.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvexCombinationMetricSandwich.lean#L10-L32

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_b7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvexCombinationMetricSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
open GlobalTheory

theorem GlobalTheory.interp_weight_mul_rpow_le_inv (t r R κ c : ℝ) (hr : 1 ≤ r) (hrR : r ≤ Real.sqrt R)
    (hR : 1 ≤ R) (hc : 0 ≤ c) (hκ : 2 * c + 2 < κ) (ht : t ≤ (r / R) ^ κ) :
    t * r ^ c ≤ R⁻¹ := by sorry
