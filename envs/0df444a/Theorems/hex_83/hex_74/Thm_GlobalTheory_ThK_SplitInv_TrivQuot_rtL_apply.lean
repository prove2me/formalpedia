-- Prove2me | Theorems.hex_83.hex_74.Thm_GlobalTheory_ThK_SplitInv_TrivQuot_rtL_apply
-- name    : GlobalTheory.ThK.SplitInv.TrivQuot.rtL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:11:45.544649+00:00
-- url     : https://prove2.me/theorems/837490e0-5322-5a5c-969a-24f1753fabee
-- title:
--   Triv Quot: rt L apply
-- statement:
--   The Triv Quot construction uses the rt L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroup.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroup.lean#L11-L11

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv GlobalTheory.ThK.SplitInv.TrivQuot
variable {H : Type} [Group H]

theorem GlobalTheory.ThK.SplitInv.TrivQuot.rtL_apply (k : H) (φ : H → ℂ) : rtL k φ = rt k φ := by sorry
