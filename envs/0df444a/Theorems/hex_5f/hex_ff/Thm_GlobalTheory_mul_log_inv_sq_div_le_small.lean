-- Prove2me | Theorems.hex_5f.hex_ff.Thm_GlobalTheory_mul_log_inv_sq_div_le_small
-- name    : GlobalTheory.mul_log_inv_sq_div_le_small
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:16:16.413546+00:00
-- url     : https://prove2.me/theorems/5fffebc8-2f54-5359-a70f-ccaf2c00ba0a
-- title:
--   Global Theory: mul log inv sq div le small
-- statement:
--   The Global Theory construction uses the mul log inv sq div le small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulLogInvSqDivLeSmall.lean#L10-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulLogInvSqDivLeSmall.lean#L10-L45

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_41.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLogInvSqDivLeSmall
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

theorem GlobalTheory.mul_log_inv_sq_div_le_small :
    ∀ (C Λ c₀ : ℝ), 0 < c₀ → ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      C * Λ * (Real.log ((s ^ 2)⁻¹) / (s ^ 2)⁻¹) ≤ s * min (c₀ / 2) (1 / 4) := by sorry
