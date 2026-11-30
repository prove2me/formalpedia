-- Prove2me | Theorems.hex_71.hex_34.Thm_LateralTheory_E_LevelsPf_Levels_of_gen
-- name    : LateralTheory.E.LevelsPf.Levels_of_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:07:43.757177+00:00
-- url     : https://prove2.me/theorems/7134d384-4b0f-4e53-a341-c39bbb8099f3
-- title:
--   Levels Pf: Levels of gen
-- statement:
--   The Levels Pf construction uses the Levels of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevelsGeneration/LevelsOfGen.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevelsGeneration/LevelsOfGen.lean#L31-L34

import Definitions.hex_8a.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels_CechLevelsOf
import Definitions.hex_15.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_LevelsOfGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LevelsPf
open LateralTheory.E.CechLevelsPf

theorem LateralTheory.E.LevelsPf.Levels_of_gen (hG : LevelsGen) : LateralTheory.E.CechLevelsPf.Levels := by sorry
