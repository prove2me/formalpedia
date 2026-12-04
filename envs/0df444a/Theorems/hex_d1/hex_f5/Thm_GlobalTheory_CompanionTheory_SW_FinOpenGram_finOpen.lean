-- Prove2me | Theorems.hex_d1.hex_f5.Thm_GlobalTheory_CompanionTheory_SW_FinOpenGram_finOpen
-- name    : GlobalTheory.CompanionTheory.SW.FinOpenGram.finOpen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:11:40.679829+00:00
-- url     : https://prove2.me/theorems/d1f58756-ab81-51f2-8629-326020da479b
-- title:
--   Fin Open Gram: fin Open
-- statement:
--   The Fin Open Gram construction uses the fin Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinitePartOpen.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinitePartOpen.lean#L9-L26

import Mathlib
import Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
import Definitions.hex_08.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePartOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.FinOpenGram

theorem GlobalTheory.CompanionTheory.SW.FinOpenGram.finOpen : PositivityTheory.PfSWUS.SchInf.FinOpen := by sorry
