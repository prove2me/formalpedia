-- Prove2me | Theorems.hex_a0.hex_fd.Thm_GlobalTheory_CompanionTheory_MultOne_WeightSumTopTypes_n2T
-- name    : GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes.n2T
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:12:06.630433+00:00
-- url     : https://prove2.me/theorems/a0fd6520-817c-56ca-974b-8b5c33449c12
-- title:
--   Weight Sum Top Types: n2 T
-- statement:
--   The Weight Sum Top Types construction uses the n2 T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/N2TopReal.lean#L127-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/N2TopReal.lean#L127-L132

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_cd.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicStandardTournament
import Definitions.hex_9a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_N2TopReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MultOne GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes.n2T : PositivityTheory.RgBcC.RealD.SecondTypeWeightsShorter := by sorry
