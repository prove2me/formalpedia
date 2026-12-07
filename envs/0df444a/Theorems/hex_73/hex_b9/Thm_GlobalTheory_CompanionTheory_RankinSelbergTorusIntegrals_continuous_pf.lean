-- Prove2me | Theorems.hex_73.hex_b9.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_continuous_pf
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.continuous_pf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:41.726392+00:00
-- url     : https://prove2.me/theorems/73b9023f-d4fd-523e-9fb7-05182c84d965
-- title:
--   Rankin Selberg Torus Integrals: continuous pf
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the continuous pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L164-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L164-L183

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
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
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.continuous_pf {ψ : AddChar F Circle} (hψ : Continuous ψ) {φ : (Fin 2 → F) → ℂ} (hφ : SB φ) :
    Continuous fun p : F × F => pf ψ φ p.1 p.2 := by sorry
