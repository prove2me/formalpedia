-- Prove2me | Theorems.hex_d3.hex_2e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_differentiableOn_tsum_weighted_DL_halfplane_f5d1b86a082b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_differentiableOn_tsum_weighted_DL_halfplane_f5d1b86a082b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:37.549618+00:00
-- url     : https://prove2.me/theorems/d32e558b-6c20-5cd6-a199-a4360b007c94
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel differentiable On tsum weighted DL halfplane f5d1b86a082b: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel differentiable On
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel differentiable On tsum weighted DL halfplane f5d1b86a082b construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel differentiable On tsum weighted DL halfplane f5d1b86a082b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/WeightSumAsFiniteDifferences.lean#L17-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/WeightSumAsFiniteDifferences.lean#L17-L58

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_05.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniValuesNegativeIntegersRationalStatement
import Definitions.hex_d8.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDifferenceConeTermEqStatement
import Definitions.hex_f6.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SizePowerLeInverseSquareProductStatement
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummableInverseSquareProductStatement
import Definitions.hex_b6.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HighDifferenceVanishesNegativeIntegerStatement
import Definitions.hex_16.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_WeightSumAsFiniteDifferences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_differentiableOn_tsum_weighted_DL_halfplane_f5d1b86a082b : ∀ (ι : Type) [Fintype ι] (r : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ), (∀ j i, 0 < a j i) → (∀ j, 0 < b j) → ∀ (B N : ℕ) (cs : List (Fin r)) (u : (Fin r → ℕ) → ℚ), Fintype.card ι * B + 2 ≤ N → BddW u →
  (∀ i, cs.count i = N ∨ ∀ m, m i ≠ 0 → u m = 0) →
  DifferentiableOn ℂ (fun s => ∑' m, (u m : ℂ) * DL cs (coneTerm a b s) m) {s | -(B : ℝ) < s.re} := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«differentiableOn_tsum_weighted_DL_halfplane» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_differentiableOn_tsum_weighted_DL_halfplane_f5d1b86a082b
