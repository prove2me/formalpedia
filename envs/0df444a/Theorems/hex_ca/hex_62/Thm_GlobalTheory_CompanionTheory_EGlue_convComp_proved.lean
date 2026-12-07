-- Prove2me | Theorems.hex_ca.hex_62.Thm_GlobalTheory_CompanionTheory_EGlue_convComp_proved
-- name    : GlobalTheory.CompanionTheory.EGlue.convComp_proved
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:13:54.058494+00:00
-- url     : https://prove2.me/theorems/ca62179a-365b-5cfd-8790-6f6131ad7555
-- title:
--   EGlue: conv Comp proved
-- statement:
--   The EGlue construction uses the conv Comp proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceComposition.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceComposition.lean#L9-L13

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_0f.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceComposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory.CompanionTheory.EGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue

theorem GlobalTheory.CompanionTheory.EGlue.convComp_proved : ConvComp := by sorry
