-- Prove2me | Theorems.hex_71.hex_e4.Thm_GlobalTheory_CompanionTheory_MultOne_WeightSumTopTypes_wtB_union
-- name    : GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes.wtB_union
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:12:07.003677+00:00
-- url     : https://prove2.me/theorems/71e4b769-f361-5f8a-9b66-b4b609c9596e
-- title:
--   Weight Sum Top Types: wt B union
-- statement:
--   The Weight Sum Top Types construction uses the wt B union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/N2TopReal.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/N2TopReal.lean#L14-L20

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

theorem GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes.wtB_union {S T : Finset (Fin n × Fin n)} (h : Disjoint S T) : wtB (S ∪ T) = wtB S + wtB T := by sorry
