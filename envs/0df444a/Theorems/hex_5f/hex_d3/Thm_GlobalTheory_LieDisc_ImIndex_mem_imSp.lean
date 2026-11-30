-- Prove2me | Theorems.hex_5f.hex_d3.Thm_GlobalTheory_LieDisc_ImIndex_mem_imSp
-- name    : GlobalTheory.LieDisc.ImIndex.mem_imSp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:00:08.614828+00:00
-- url     : https://prove2.me/theorems/5fd3e299-3746-4eba-9c83-989e2396ba96
-- title:
--   Im Index: mem im Sp
-- statement:
--   The Im Index construction uses the mem im Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImaginaryLatticeScalingIndex.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImaginaryLatticeScalingIndex.lean#L22-L22

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_97.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLatticeScalingIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
noncomputable section
open GlobalTheory GlobalTheory.LieDisc GlobalTheory.LieDisc.ImIndex
open NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.LieDisc.ImIndex.mem_imSp {a : E} : a ∈ imSp E ↔ cc a = -a := by sorry
