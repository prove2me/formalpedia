-- Prove2me | Theorems.hex_89.hex_89.Thm_GlobalTheory_CompanionTheory_EdgeMap_resLoc
-- name    : GlobalTheory.CompanionTheory.EdgeMap.resLoc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:36:55.251609+00:00
-- url     : https://prove2.me/theorems/89899bb6-5286-5bfb-a386-fb051653cf15
-- title:
--   Edge Map: res Loc
-- statement:
--   The Edge Map construction uses the res Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResLoc.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResLoc.lean#L9-L11

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_62.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExact
import Definitions.hex_df.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeMap

theorem GlobalTheory.CompanionTheory.EdgeMap.resLoc : CrystallineSemistableComparison.E.ResLoc := by sorry
