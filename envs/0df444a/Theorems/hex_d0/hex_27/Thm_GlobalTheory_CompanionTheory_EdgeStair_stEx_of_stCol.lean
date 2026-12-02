-- Prove2me | Theorems.hex_d0.hex_27.Thm_GlobalTheory_CompanionTheory_EdgeStair_stEx_of_stCol
-- name    : GlobalTheory.CompanionTheory.EdgeStair.stEx_of_stCol
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:27:21.144953+00:00
-- url     : https://prove2.me/theorems/d027551c-f05c-5119-aad0-f29bf5e583f4
-- title:
--   Edge Stair: st Ex of st Col
-- statement:
--   The Edge Stair construction uses the st Ex of st Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StExOfStCol.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StExOfStCol.lean#L10-L30

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_a8.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StExOfStCol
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeStair

theorem GlobalTheory.CompanionTheory.EdgeStair.stEx_of_stCol : CrystallineSemistableComparison.E.StCol → CrystallineSemistableComparison.E.StEx := by sorry
