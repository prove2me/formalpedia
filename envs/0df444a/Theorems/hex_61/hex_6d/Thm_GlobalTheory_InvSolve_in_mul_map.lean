-- Prove2me | Theorems.hex_61.hex_6d.Thm_GlobalTheory_InvSolve_in_mul_map
-- name    : GlobalTheory.InvSolve.in_mul_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:53:51.994386+00:00
-- url     : https://prove2.me/theorems/616d58aa-a0dd-51d0-8c8d-3cc469b0b7ef
-- title:
--   Inv Solve: in mul map
-- statement:
--   The Inv Solve construction uses the in mul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffsInIdealSolutionOfUnipotentSeriesMatrix.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffsInIdealSolutionOfUnipotentSeriesMatrix.lean#L16-L27

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_a0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffsInIdealSolutionOfUnipotentSeriesMatrix
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.InvSolve

theorem GlobalTheory.InvSolve.in_mul_map {B Q σ : Type} [CommRing B] [CommRing Q] [Algebra B Q] (N : Ideal B)
    (f : MvPowerSeries σ Q) (h : MvPowerSeries σ B) (hf : In N f) :
    In N (f * map (algebraMap B Q) h) := by sorry
