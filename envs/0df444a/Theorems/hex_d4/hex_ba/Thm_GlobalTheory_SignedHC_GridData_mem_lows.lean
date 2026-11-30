-- Prove2me | Theorems.hex_d4.hex_ba.Thm_GlobalTheory_SignedHC_GridData_mem_lows
-- name    : GlobalTheory.SignedHC.GridData.mem_lows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:11:20.769402+00:00
-- url     : https://prove2.me/theorems/d4ba6d8a-c6f6-5b19-bf94-cd22aebf6f8d
-- title:
--   Grid Data: mem lows
-- statement:
--   The Grid Data construction uses the mem lows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L852-L853
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L852-L853

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
open GlobalTheory.SignedHC.GridData
variable (G : GridData)
variable {G}

theorem GlobalTheory.SignedHC.GridData.mem_lows {x : ℚ} : x ∈ G.lows ↔ ∃ l, 1 ≤ l ∧ l ≤ G.m ∧ x = -(G.b l : ℚ) := by sorry
