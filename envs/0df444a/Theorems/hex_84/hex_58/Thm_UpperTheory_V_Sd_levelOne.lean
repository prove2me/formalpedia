-- Prove2me | Theorems.hex_84.hex_58.Thm_UpperTheory_V_Sd_levelOne
-- name    : UpperTheory.V.Sd.levelOne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:22:29.749485+00:00
-- url     : https://prove2.me/theorems/84581f2b-a9d5-5241-a37b-9728a4d613aa
-- title:
--   Sd: level One
-- statement:
--   The Sd construction uses the level One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/LevelOne.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/LevelOne.lean#L76-L83

import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Definitions.hex_ca.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_LevelOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ModularForm

theorem UpperTheory.V.Sd.levelOne :
    UpperTheory.V.Sd.LevelOne := by sorry
