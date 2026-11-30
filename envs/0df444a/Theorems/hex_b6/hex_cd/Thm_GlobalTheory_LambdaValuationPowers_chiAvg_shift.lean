-- Prove2me | Theorems.hex_b6.hex_cd.Thm_GlobalTheory_LambdaValuationPowers_chiAvg_shift
-- name    : GlobalTheory.LambdaValuationPowers.chiAvg_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:00:00.623789+00:00
-- url     : https://prove2.me/theorems/b6cdd670-fa39-5e15-80fa-56f6971b141a
-- title:
--   Lambda Valuation Powers: chi Avg shift
-- statement:
--   The Lambda Valuation Powers construction uses the chi Avg shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SumMulCoPtSbEqSumInv.lean#L111-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SumMulCoPtSbEqSumInv.lean#L111-L118

import Mathlib
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_27.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SumMulCoPtSbEqSumInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers
variable {K : Type*} [Field K] [CharZero K]
omit [CharZero K]

theorem GlobalTheory.LambdaValuationPowers.chiAvg_shift (N p m k : ℕ) [NeZero N] (ψ : DirichletCharacter K (p ^ m)) (χ : DirichletCharacter K N)
    (c d x : ℤ) (t : (ZMod N)ˣ) (s : ℕ) :
    ∑ δ : (ZMod N)ˣ, (χ (δ : ZMod N))⁻¹ * coPtSb N p m k ψ c d (((t : ZMod N).val : ℤ) * (x * ((δ : ZMod N).val : ℤ)))
        (((t : ZMod N).val : ℤ) * ((δ : ZMod N).val : ℤ)) s =
      χ (t : ZMod N) * chiAvg N p m k ψ (fun n => χ (n : ZMod N)) c d x s := by sorry
