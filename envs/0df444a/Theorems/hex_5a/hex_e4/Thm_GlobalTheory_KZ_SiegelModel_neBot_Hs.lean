-- Prove2me | Theorems.hex_5a.hex_e4.Thm_GlobalTheory_KZ_SiegelModel_neBot_Hs
-- name    : GlobalTheory.KZ.SiegelModel.neBot_Hs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:36:09.313929+00:00
-- url     : https://prove2.me/theorems/5ae42cc9-9b54-400e-85c7-6ab8ecb5357e
-- title:
--   Siegel Model: ne Bot Hs
-- statement:
--   The Siegel Model construction uses the ne Bot Hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SiegelNeZeroIff.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SiegelNeZeroIff.lean#L16-L25

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SiegelModel
open GlobalTheory.Sieg GlobalTheory.Sieg.Model

theorem GlobalTheory.KZ.SiegelModel.neBot_Hs : (Filter.codiscreteWithin Hs).NeBot := by sorry
