-- Prove2me | Theorems.hex_bc.hex_ba.Thm_GlobalTheory_isIntegral_int_mem_every_valuationSubring
-- name    : GlobalTheory.isIntegral_int_mem_every_valuationSubring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:28:27.470391+00:00
-- url     : https://prove2.me/theorems/bcbab3d5-7ed3-427b-a9f1-37e0a7900ebf
-- title:
--   Global Theory: is Integral int mem every valuation Subring
-- statement:
--   The Global Theory construction uses the is Integral int mem every valuation Subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsetPrimesMemValuationSubringOver.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsetPrimesMemValuationSubringOver.lean#L9-L14

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_37.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetPrimesMemValuationSubringOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory

theorem GlobalTheory.isIntegral_int_mem_every_valuationSubring {F : Type} [Field F] (V : ValuationSubring F)
    {y : F} (hy : IsIntegral ℤ y) : y ∈ V := by sorry
