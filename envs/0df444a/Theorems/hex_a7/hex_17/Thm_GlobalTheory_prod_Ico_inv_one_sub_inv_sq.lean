-- Prove2me | Theorems.hex_a7.hex_17.Thm_GlobalTheory_prod_Ico_inv_one_sub_inv_sq
-- name    : GlobalTheory.prod_Ico_inv_one_sub_inv_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:56.627299+00:00
-- url     : https://prove2.me/theorems/a71734f4-154c-47a1-b9f8-04f84b9ad18e
-- title:
--   Global Theory: prod Ico inv one sub inv sq
-- statement:
--   The Global Theory construction uses the prod Ico inv one sub inv sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowZetaTwoAddLeTwo.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowZetaTwoAddLeTwo.lean#L6-L18

import Mathlib
import Definitions.hex_66.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowZetaTwoAddLeTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.prod_Ico_inv_one_sub_inv_sq (M : ℕ) :
    ∏ n ∈ Finset.Ico 2 (M + 2), (1 - 1 / (n : ℝ) ^ 2)⁻¹ = 2 * ((M : ℝ) + 1) / ((M : ℝ) + 2) := by sorry
