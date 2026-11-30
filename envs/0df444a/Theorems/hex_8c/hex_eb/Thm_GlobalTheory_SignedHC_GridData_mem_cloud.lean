-- Prove2me | Theorems.hex_8c.hex_eb.Thm_GlobalTheory_SignedHC_GridData_mem_cloud
-- name    : GlobalTheory.SignedHC.GridData.mem_cloud
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:35:25.517842+00:00
-- url     : https://prove2.me/theorems/8ceb8768-bc36-4be6-a98e-132cf163fde5
-- title:
--   Grid Data: mem cloud
-- statement:
--   The Grid Data construction uses the mem cloud property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L849-L850
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L849-L850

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

theorem GlobalTheory.SignedHC.GridData.mem_cloud {x : ℚ} : x ∈ G.cloud ↔ ∃ i, 2 ≤ i ∧ i ≤ G.k ∧ x = G.v i := by sorry
