-- Prove2me | Theorems.hex_d6.hex_ae.Thm_GlobalTheory_Mem_HD_levelTied_of_levEx
-- name    : GlobalTheory.Mem.HD.levelTied_of_levEx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:29:51.060953+00:00
-- url     : https://prove2.me/theorems/d6aeaf39-c781-5131-9a58-37654d8f9b03
-- title:
--   HD: level Tied of lev Ex
-- statement:
--   The HD construction uses the level Tied of lev Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTiedOfLevEx.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTiedOfLevEx.lean#L5-L8

import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTiedOfLevEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem.HD

theorem GlobalTheory.Mem.HD.levelTied_of_levEx : ∀ D : D7, LevEx D → Formalism.L2.Host.LevelTied D := by sorry
