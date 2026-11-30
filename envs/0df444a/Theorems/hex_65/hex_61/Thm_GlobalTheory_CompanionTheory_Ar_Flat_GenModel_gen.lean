-- Prove2me | Theorems.hex_65.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_gen
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.GenModel.gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:44:04.837447+00:00
-- url     : https://prove2.me/theorems/6561bd2d-fd86-407b-bf14-4cae2dd1c649
-- title:
--   Gen Model: gen
-- statement:
--   The Gen Model construction uses the gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L205-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L205-L209

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
open CptModel

theorem GlobalTheory.CompanionTheory.Ar.Flat.GenModel.gen : IsLineGenOn (line ![2, 0]) (line ![0, 1]) 1 1 (exteriorPower.ιMulti ℚ 1 ![![2, 0]])
    (exteriorPower.ιMulti ℚ 1 ![![0, 1]]) Set.univ := by sorry
