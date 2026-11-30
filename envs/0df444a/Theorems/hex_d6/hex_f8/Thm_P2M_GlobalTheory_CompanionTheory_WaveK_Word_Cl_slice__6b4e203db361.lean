-- Prove2me | Theorems.hex_d6.hex_f8.Thm_P2M_GlobalTheory_CompanionTheory_WaveK_Word_Cl_slice__6b4e203db361
-- name    : P2M_GlobalTheory_CompanionTheory_WaveK_Word_Cl_slice__6b4e203db361
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:07.528502+00:00
-- url     : https://prove2.me/theorems/d6f8f2ff-74bf-5c56-916d-01a094c237c8
-- title:
--   P2 M Global Theory Companion Theory Wave K Word Cl slice  6b4e203db361: P2 M Global Theory Companion Theory Wave K Word Cl slice  6b4e203db361
-- statement:
--   The P2 M Global Theory Companion Theory Wave K Word Cl slice  6b4e203db361 construction uses the P2 M Global Theory Companion Theory Wave K Word Cl slice  6b4e203db361 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableG.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableG.lean#L44-L46

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_06.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistence
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory.WaveK.Word
variable {n : ℕ}
variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L]

theorem P2M_GlobalTheory_CompanionTheory_WaveK_Word_Cl_slice__6b4e203db361 {K : Mat n → Mat n → L} (h : Cl K) {x : Mat n} (hx : x ∈ GLs n) :
    ContDiffOn ℝ ∞ (fun y => K x y) (GLs n) := by sorry

alias «GlobalTheory».«CompanionTheory».«WaveK».«Word».«Cl».«slice'» := P2M_GlobalTheory_CompanionTheory_WaveK_Word_Cl_slice__6b4e203db361
