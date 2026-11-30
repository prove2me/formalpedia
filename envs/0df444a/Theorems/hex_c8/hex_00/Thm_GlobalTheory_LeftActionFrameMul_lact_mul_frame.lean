-- Prove2me | Theorems.hex_c8.hex_00.Thm_GlobalTheory_LeftActionFrameMul_lact_mul_frame
-- name    : GlobalTheory.LeftActionFrameMul.lact_mul_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:20:26.997934+00:00
-- url     : https://prove2.me/theorems/c8008b0b-2037-5d31-8ce2-35c0f86689cb
-- title:
--   Left Action Frame Mul: lact mul frame
-- statement:
--   The Left Action Frame Mul construction uses the lact mul frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LactMulFrame.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LactMulFrame.lean#L9-L15

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_be.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LactMulFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LeftActionFrameMul
open ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.LeftActionFrameMul.lact_mul_frame {E : Type} [Field E] {r : ℕ} {Ψ : Finset (E →+* ℂ)}
    (γ' γ : GL (Fin r) E) (x : Frame Ψ r) : lact (γ' * γ) x = lact γ' (lact γ x) := by sorry
