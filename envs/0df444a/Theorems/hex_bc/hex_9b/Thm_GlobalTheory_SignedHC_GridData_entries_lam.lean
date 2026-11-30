-- Prove2me | Theorems.hex_bc.hex_9b.Thm_GlobalTheory_SignedHC_GridData_entries_lam
-- name    : GlobalTheory.SignedHC.GridData.entries_lam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:33:16.716102+00:00
-- url     : https://prove2.me/theorems/bc9b9a73-e75e-426d-ba8e-6d5bc2f176bf
-- title:
--   Grid Data: entries lam
-- statement:
--   The Grid Data construction uses the entries lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L886-L887
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L886-L887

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
variable (G)

theorem GlobalTheory.SignedHC.GridData.entries_lam : entries G.lam = G.tops ∪ G.cloudHalf := by sorry
