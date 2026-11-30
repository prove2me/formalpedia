-- Prove2me | Theorems.hex_ca.hex_09.Thm_GlobalTheory_LambdaValuationPowers_chiAvg_inv
-- name    : GlobalTheory.LambdaValuationPowers.chiAvg_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:57:04.738113+00:00
-- url     : https://prove2.me/theorems/ca09270c-58ab-5599-a3db-0c40adc9a604
-- title:
--   Lambda Valuation Powers: chi Avg inv
-- statement:
--   The Lambda Valuation Powers construction uses the chi Avg inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SumMulCoPtSbEqSumInv.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SumMulCoPtSbEqSumInv.lean#L68-L72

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

theorem GlobalTheory.LambdaValuationPowers.chiAvg_inv (N p m k : ℕ) [NeZero N] (ψ : DirichletCharacter K (p ^ m)) (χ : DirichletCharacter K N)
    (c d x : ℤ) (s : ℕ) :
    chiAvg N p m k ψ (fun n => χ⁻¹ (n : ZMod N)) c d x s =
      ∑ δ : (ZMod N)ˣ, χ (δ : ZMod N) * coPtSb N p m k ψ c d (x * ((δ : ZMod N).val : ℤ)) ((δ : ZMod N).val : ℤ) s := by sorry
