-- Prove2me | Theorems.hex_a8.hex_db.Thm_GlobalTheory_WholeFlag_Glue_antiDiag_mulVec_rev
-- name    : GlobalTheory.WholeFlag.Glue.antiDiag_mulVec_rev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:24:14.24636+00:00
-- url     : https://prove2.me/theorems/a8dbfd36-fd53-5a7f-9e07-451d5cd22b52
-- title:
--   Glue: anti Diag mul Vec rev
-- statement:
--   The Glue construction uses the anti Diag mul Vec rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameDetNeZero.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameDetNeZero.lean#L10-L28

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_22.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetNeZero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue

theorem GlobalTheory.WholeFlag.Glue.antiDiag_mulVec_rev {κ : Type} [Field κ] {g : ℕ} (b : Fin g → κ) (i : Fin g) :
    (antiDiag κ g *ᵥ b) i = b i.rev := by sorry
