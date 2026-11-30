-- Prove2me | Theorems.hex_d5.hex_8c.Thm_GlobalTheory_T_extMap_comp_extMap
-- name    : GlobalTheory.T.extMap_comp_extMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:31:49.572058+00:00
-- url     : https://prove2.me/theorems/d58cd982-037f-5e76-86c5-b36b795c056a
-- title:
--   T: ext Map comp ext Map
-- statement:
--   The T construction uses the ext Map comp ext Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapCompStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapCompStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.extMap_comp_extMap : ∀ {m : ℕ} (φ ψ : Matrix (Fin m) (Fin m) ℂ), extMap φ ∘L extMap ψ = extMap (ψ * φ) := by sorry
