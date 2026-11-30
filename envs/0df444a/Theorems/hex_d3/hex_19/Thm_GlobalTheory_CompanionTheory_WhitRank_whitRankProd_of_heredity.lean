-- Prove2me | Theorems.hex_d3.hex_19.Thm_GlobalTheory_CompanionTheory_WhitRank_whitRankProd_of_heredity
-- name    : GlobalTheory.CompanionTheory.WhitRank.whitRankProd_of_heredity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:08:05.755313+00:00
-- url     : https://prove2.me/theorems/d31983e4-1219-5bfe-8995-b2332b6c1113
-- title:
--   Whit Rank: whit Rank Prod of heredity
-- statement:
--   The Whit Rank construction uses the whit Rank Prod of heredity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinrankEqProdOfNonemptyEquiv.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinrankEqProdOfNonemptyEquiv.lean#L24-L29

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_f2.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankEqProdOfNonemptyEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitRank

theorem GlobalTheory.CompanionTheory.WhitRank.whitRankProd_of_heredity : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], WhitHeredity k → WhitRankProd k := by sorry
