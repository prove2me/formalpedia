-- Prove2me | Theorems.hex_ba.hex_5f.Thm_GlobalTheory_CompanionTheory_QuotStageInt_quotStage_holds
-- name    : GlobalTheory.CompanionTheory.QuotStageInt.quotStage_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:08:34.087275+00:00
-- url     : https://prove2.me/theorems/ba5fc165-ee76-5f9c-a411-cccb42c6b9e5
-- title:
--   Quot Stage Int: quot Stage holds
-- statement:
--   The Quot Stage Int construction uses the quot Stage holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnormOfRealToRealLe.lean#L279-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnormOfRealToRealLe.lean#L279-L345

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_b7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnormOfRealToRealLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotStageInt

theorem GlobalTheory.CompanionTheory.QuotStageInt.quotStage_holds : PositivityTheory.Rg.BcB.D4.QuotStage := by sorry
