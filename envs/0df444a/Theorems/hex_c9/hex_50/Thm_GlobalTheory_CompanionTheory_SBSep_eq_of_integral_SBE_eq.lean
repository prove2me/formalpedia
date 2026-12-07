-- Prove2me | Theorems.hex_c9.hex_50.Thm_GlobalTheory_CompanionTheory_SBSep_eq_of_integral_SBE_eq
-- name    : GlobalTheory.CompanionTheory.SBSep.eq_of_integral_SBE_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:27:47.924147+00:00
-- url     : https://prove2.me/theorems/c9501eed-d950-59f5-b726-e6104ff127db
-- title:
--   SBSep: eq of integral SBE eq
-- statement:
--   The SBSep construction uses the eq of integral SBE eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousEqOfSchwartzPairing.lean#L10-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousEqOfSchwartzPairing.lean#L10-L66

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_59.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousEqOfSchwartzPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SBSep

theorem GlobalTheory.CompanionTheory.SBSep.eq_of_integral_SBE_eq (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [μ.IsAddHaarMeasure] (P Q : K → ℂ) (hP : Continuous P) (hQ : Continuous Q)
    (h : ∀ Φ ∈ SBE K, ∫ z, Φ z * P z ∂μ = ∫ z, Φ z * Q z ∂μ) : P = Q := by sorry
