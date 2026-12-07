-- Prove2me | Theorems.hex_62.hex_72.Thm_GlobalTheory_CxForm_RealPull_cjCoef_mul
-- name    : GlobalTheory.CxForm.RealPull.cjCoef_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:19:00.851287+00:00
-- url     : https://prove2.me/theorems/62722d06-b77e-5694-8c23-1be8fd1c8cce
-- title:
--   Real Pull: cj Coef mul
-- statement:
--   The Real Pull construction uses the cj Coef mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesRealForm.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesRealForm.lean#L37-L46

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_59.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.CxForm Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.RealPull
variable {n m : ℕ}

theorem GlobalTheory.CxForm.RealPull.cjCoef_mul (a b : Alt n) : cjCoef n (a * b) = cjCoef n a * cjCoef n b := by sorry
