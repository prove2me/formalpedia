-- Prove2me | Theorems.hex_77.hex_29.Thm_GlobalTheory_T_base_curvature_terms_sum_zero
-- name    : GlobalTheory.T.base_curvature_terms_sum_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:32:07.343879+00:00
-- url     : https://prove2.me/theorems/7729ac6b-3175-4749-bd46-559c83ae99e2
-- title:
--   T: base curvature terms sum zero
-- statement:
--   The T construction uses the base curvature terms sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseCurvatureTermsSumZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseCurvatureTermsSumZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZero
import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_56.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.base_curvature_terms_sum_zero : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} (β : Fin n → E) {φ : E → ℂ} {b : E}, ContDiffAt ℝ 2 φ b → ∀ (w : Ext (n + n + g)), ∑ i, (baseD β (fun b' => d10 φ b' (β i)) b (wedge (dt g i) w) + baseD β (fun b' => d01 φ b' (β i)) b (wedge (dtb g i) w)) = 0 := by sorry
