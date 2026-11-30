-- Prove2me | Theorems.hex_74.hex_94.Thm_GlobalTheory_LieDisc_ImIndex_finrank_imSp
-- name    : GlobalTheory.LieDisc.ImIndex.finrank_imSp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:44:40.94873+00:00
-- url     : https://prove2.me/theorems/74946b68-49a1-4750-830f-50676ec691ba
-- title:
--   Im Index: finrank im Sp
-- statement:
--   The Im Index construction uses the finrank im Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImaginaryLatticeScalingIndex.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImaginaryLatticeScalingIndex.lean#L56-L64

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

theorem GlobalTheory.LieDisc.ImIndex.finrank_imSp : Module.finrank ℚ (imSp E) = fdeg E := by sorry
