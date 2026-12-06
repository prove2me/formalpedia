-- Prove2me | Theorems.hex_d8.hex_61.Thm_GlobalTheory_DetEqv_BlockForm_blockIndex_one
-- name    : GlobalTheory.DetEqv.BlockForm.blockIndex_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:59:23.805107+00:00
-- url     : https://prove2.me/theorems/d8616c2a-2aad-5309-94a7-95f158d21565
-- title:
--   Block Form: block Index one
-- statement:
--   The Block Form construction uses the block Index one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalBlock.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalBlock.lean#L16-L17

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.BlockForm

theorem GlobalTheory.DetEqv.BlockForm.blockIndex_one (x m : ℕ) (j : Fin m) : GlobalTheory.ThK.MidJac.e2 x m ⟨1, j⟩ = Fin.natAdd x j := by sorry
