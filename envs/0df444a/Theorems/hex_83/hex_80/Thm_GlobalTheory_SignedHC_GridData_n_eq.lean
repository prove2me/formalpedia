-- Prove2me | Theorems.hex_83.hex_80.Thm_GlobalTheory_SignedHC_GridData_n_eq
-- name    : GlobalTheory.SignedHC.GridData.n_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:17:21.348161+00:00
-- url     : https://prove2.me/theorems/83800209-2533-4196-ba1f-b0dd12288c5f
-- title:
--   Grid Data: n eq
-- statement:
--   The Grid Data construction uses the n eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L821-L821
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L821-L821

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

theorem GlobalTheory.SignedHC.GridData.n_eq : G.n = G.k + G.m := by sorry
