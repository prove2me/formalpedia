-- Prove2me | Theorems.hex_ae.hex_dc.Thm_GlobalTheory_CompanionTheory_BernBridge_Split_indIrredLt_of
-- name    : GlobalTheory.CompanionTheory.BernBridge.Split.indIrredLt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:57:47.775288+00:00
-- url     : https://prove2.me/theorems/aedcf160-ff7f-54bb-b13b-0cf75262841f
-- title:
--   Split: ind Irred Lt of
-- statement:
--   The Split construction uses the ind Irred Lt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinSplitOfNarrow.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinSplitOfNarrow.lean#L29-L48

import Mathlib
import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Definitions.hex_a9.hex_6b.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_RamifiedMultiplicityOneOfBernstein
import Definitions.hex_4f.hex_50.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitTop
import Definitions.hex_bd.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinSplitOfNarrow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BernBridge GlobalTheory.CompanionTheory.BernBridge.Split
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitLoc.Unr

theorem GlobalTheory.CompanionTheory.BernBridge.Split.indIrredLt_of (NB : NarrowBernstein) : IndIrredLt := by sorry
