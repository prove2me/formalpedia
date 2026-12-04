-- Prove2me | Theorems.hex_69.hex_fe.Thm_GlobalTheory_RatHomology_finrank_rat_tensor
-- name    : GlobalTheory.RatHomology.finrank_rat_tensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:57:27.477482+00:00
-- url     : https://prove2.me/theorems/69fed66a-933c-571c-8870-75d844e9a0d4
-- title:
--   Rat Homology: finrank rat tensor
-- statement:
--   The Rat Homology construction uses the finrank rat tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRatHomology.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRatHomology.lean#L7-L10

import Mathlib
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_16.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRatHomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory GlobalTheory.RatHomology

theorem GlobalTheory.RatHomology.finrank_rat_tensor (M : Type) [AddCommGroup M] [Module ℤ M] :
    Module.finrank ℚ (ℚ ⊗[ℤ] M) = Module.finrank ℤ M := by sorry
