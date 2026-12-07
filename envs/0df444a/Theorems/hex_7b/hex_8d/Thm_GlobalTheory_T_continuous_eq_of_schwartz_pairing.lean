-- Prove2me | Theorems.hex_7b.hex_8d.Thm_GlobalTheory_T_continuous_eq_of_schwartz_pairing
-- name    : GlobalTheory.T.continuous_eq_of_schwartz_pairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:29:33.687926+00:00
-- url     : https://prove2.me/theorems/7b8de750-69b3-59ef-8c0c-5e3a1cc0173d
-- title:
--   T: continuous eq of schwartz pairing
-- statement:
--   The T construction uses the continuous eq of schwartz pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousEqOfSchwartzPairingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousEqOfSchwartzPairingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_59.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousEqOfSchwartzPairing
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_f0.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousEqOfSchwartzPairingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_eq_of_schwartz_pairing : ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] (P Q : K → ℂ), Continuous P → Continuous Q → (∀ Φ ∈ SBE K, ∫ z, Φ z * P z ∂μ = ∫ z, Φ z * Q z ∂μ) → P = Q := by sorry
