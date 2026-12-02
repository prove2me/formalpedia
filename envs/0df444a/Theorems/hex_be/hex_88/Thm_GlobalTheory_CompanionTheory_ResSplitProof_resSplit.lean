-- Prove2me | Theorems.hex_be.hex_88.Thm_GlobalTheory_CompanionTheory_ResSplitProof_resSplit
-- name    : GlobalTheory.CompanionTheory.ResSplitProof.resSplit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:27:16.433431+00:00
-- url     : https://prove2.me/theorems/be887448-4e11-54ab-b705-9accc7ed260a
-- title:
--   Res Split Proof: res Split
-- statement:
--   The Res Split Proof construction uses the res Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResSplit.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResSplit.lean#L13-L35

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_bc.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResSplit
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ResSplitProof

theorem GlobalTheory.CompanionTheory.ResSplitProof.resSplit : CrystallineSemistableComparison.E.ResLoc → CrystallineSemistableComparison.E.LocSplit → CrystallineSemistableComparison.E.LcCover → CrystallineSemistableComparison.E.ResSplit := by sorry
