-- Prove2me | Theorems.hex_d5.hex_20.Thm_GlobalTheory_T_cone_series_differentiable_left_strip
-- name    : GlobalTheory.T.cone_series_differentiable_left_strip
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:43.088063+00:00
-- url     : https://prove2.me/theorems/d520ce96-a394-556a-82cb-67bdd255ac7d
-- title:
--   T: cone series differentiable left strip
-- statement:
--   The T construction uses the cone series differentiable left strip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/WeightSumAsFiniteDifferencesStatement.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/WeightSumAsFiniteDifferencesStatement.lean#L14-L17

import Mathlib
import Definitions.hex_16.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_WeightSumAsFiniteDifferences
import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_05.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniValuesNegativeIntegersRationalStatement
import Definitions.hex_d8.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDifferenceConeTermEqStatement
import Definitions.hex_f6.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SizePowerLeInverseSquareProductStatement
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummableInverseSquareProductStatement
import Definitions.hex_b6.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HighDifferenceVanishesNegativeIntegerStatement
import Definitions.hex_67.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_WeightSumAsFiniteDifferencesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cone_series_differentiable_left_strip : ∀ (ι : Type) [Fintype ι] (r : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ), (∀ j i, 0 < a j i) → (∀ j, 0 < b j) → ∀ (B N : ℕ) (cs : List (Fin r)) (u : (Fin r → ℕ) → ℚ), Fintype.card ι * B + 2 ≤ N → BddW u →
  (∀ i, cs.count i = N ∨ ∀ m, m i ≠ 0 → u m = 0) →
  DifferentiableOn ℂ (fun s => ∑' m, (u m : ℂ) * DL cs (coneTerm a b s) m) {s | -(B : ℝ) < s.re} := by sorry
