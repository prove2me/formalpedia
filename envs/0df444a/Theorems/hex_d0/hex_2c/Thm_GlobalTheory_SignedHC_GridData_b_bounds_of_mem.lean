-- Prove2me | Theorems.hex_d0.hex_2c.Thm_GlobalTheory_SignedHC_GridData_b_bounds_of_mem
-- name    : GlobalTheory.SignedHC.GridData.b_bounds_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:57:51.782035+00:00
-- url     : https://prove2.me/theorems/d02c87f8-c705-5301-a935-52a38dcb9b0b
-- title:
--   Grid Data: b bounds of mem
-- statement:
--   The Grid Data construction uses the b bounds of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SignedParametersBounded.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SignedParametersBounded.lean#L17-L24

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_fb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedParametersBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.GridData

theorem GlobalTheory.SignedHC.GridData.b_bounds_of_mem (G : GridData) {l : ℕ} (h1 : 1 ≤ l) (hm : l ≤ G.m) : G.b 1 ≤ G.b l ∧ G.b l ≤ G.b G.m := by sorry
