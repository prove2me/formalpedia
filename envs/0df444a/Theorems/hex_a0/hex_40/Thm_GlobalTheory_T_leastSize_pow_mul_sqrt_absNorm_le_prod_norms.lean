-- Prove2me | Theorems.hex_a0.hex_40.Thm_GlobalTheory_T_leastSize_pow_mul_sqrt_absNorm_le_prod_norms
-- name    : GlobalTheory.T.leastSize_pow_mul_sqrt_absNorm_le_prod_norms
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:32:52.637522+00:00
-- url     : https://prove2.me/theorems/a0402dc5-9e47-5dfc-95e7-ef2009e90c1d
-- title:
--   T: least Size pow mul sqrt abs Norm le prod norms
-- statement:
--   The T construction uses the least Size pow mul sqrt abs Norm le prod norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeastSizePowMulSqrtAbsNormLeProdNormsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeastSizePowMulSqrtAbsNormLeProdNormsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_db.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeastSizePowMulSqrtAbsNormLeProdNorms
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_ff.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeastSizePowMulSqrtAbsNormLeProdNormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Formalism.MainNotions.S GlobalTheory.Count Formalism.REAL Formalism.HN
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.leastSize_pow_mul_sqrt_absNorm_le_prod_norms : ∀ (I : AutInst) (x : I.GA) (𝔪 : Ideal (𝓞 I.E)), 𝔪 ≠ ⊥ → ∀ w ∈ 𝔪 • lamX I x, w ≠ 0 → least I x ^ I.f * Real.sqrt (Ideal.absNorm 𝔪) ≤ ∏ v, Real.sqrt (∑ i, ‖(uMat (x.1 v)⁻¹ *ᵥ ((I.P v)⁻¹ *ᵥ fun j => I.φ v (w j))) i‖ ^ 2) := by sorry
