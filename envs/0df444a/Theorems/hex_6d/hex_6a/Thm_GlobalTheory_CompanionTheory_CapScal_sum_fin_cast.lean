-- Prove2me | Theorems.hex_6d.hex_6a.Thm_GlobalTheory_CompanionTheory_CapScal_sum_fin_cast
-- name    : GlobalTheory.CompanionTheory.CapScal.sum_fin_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:47:14.663579+00:00
-- url     : https://prove2.me/theorems/6d6abf29-17fb-535c-b5b1-fe3808a7b488
-- title:
--   Cap Scal: sum fin cast
-- statement:
--   The Cap Scal construction uses the sum fin cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L425-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L425-L432

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_a9.hex_53.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_sum_fin_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapScal
open Polynomial

theorem GlobalTheory.CompanionTheory.CapScal.sum_fin_cast (m : ℕ) : ∑ k : Fin (m + 1), ((k : ℕ) : ℂ) = (m : ℂ) * ((m : ℂ) + 1) / 2 := by sorry
