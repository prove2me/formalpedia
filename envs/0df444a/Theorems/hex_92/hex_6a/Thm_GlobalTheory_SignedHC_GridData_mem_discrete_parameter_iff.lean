-- Prove2me | Theorems.hex_92.hex_6a.Thm_GlobalTheory_SignedHC_GridData_mem_discrete_parameter_iff
-- name    : GlobalTheory.SignedHC.GridData.mem_discrete_parameter_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:34:45.612869+00:00
-- url     : https://prove2.me/theorems/926af5ac-561a-4117-ac29-491241a905d4
-- title:
--   Grid Data: mem discrete parameter iff
-- statement:
--   The Grid Data construction uses the mem discrete parameter iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L865-L867
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L865-L867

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

theorem GlobalTheory.SignedHC.GridData.mem_discrete_parameter_iff {x : ℚ × Bool} : x ∈ G.parD0 ↔
    (x.1 ∈ G.cloud ∧ x.2 = true) ∨ ∃ l, 1 ≤ l ∧ l ≤ G.m ∧ x = (-(G.b l : ℚ), decide (Even (l - 1))) := by sorry
