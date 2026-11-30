-- Prove2me | Theorems.hex_bc.hex_d7.Thm_GlobalTheory_intMatrix_smul_sum_norm_le
-- name    : GlobalTheory.intMatrix_smul_sum_norm_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:21.58981+00:00
-- url     : https://prove2.me/theorems/bcd72952-947f-5cf8-8b6f-8b6bf29f83de
-- title:
--   Global Theory: int Matrix smul sum norm le
-- statement:
--   The Global Theory construction uses the int Matrix smul sum norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyGrowthSpreadOfIntegralMonodromy.lean#L6-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyGrowthSpreadOfIntegralMonodromy.lean#L6-L19

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyGrowthSpreadOfIntegralMonodromy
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

theorem GlobalTheory.intMatrix_smul_sum_norm_le {m g : ℕ} (M : Fin m → Fin m → ℤ) (x y : Fin m → Fin g → ℂ)
    (h : ∀ j, y j = ∑ i, M j i • x i) :
    ‖y‖ ≤ (∑ j, ∑ i, ‖M j i‖) * ‖x‖ := by sorry
