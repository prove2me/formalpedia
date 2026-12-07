-- Prove2me | Theorems.hex_73.hex_00.Thm_GlobalTheory_CompanionTheory_LFDual_ZRho_integrable_and_integral_Atau
-- name    : GlobalTheory.CompanionTheory.LFDual.ZRho.integrable_and_integral_Atau
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:26.044586+00:00
-- url     : https://prove2.me/theorems/730085cd-bda9-5d9b-a2e2-3e74d6c185bf
-- title:
--   ZRho: integrable and integral Atau
-- statement:
--   The ZRho construction uses the integrable and integral Atau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalZetaOfAnnulusFunction.lean#L76-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalZetaOfAnnulusFunction.lean#L76-L115

import Mathlib
import Definitions.hex_5f.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_FComb
import Definitions.hex_8a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFinitePlaneMeasure
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Filter Topology
open scoped ValuativeRel
open Ad3 Ad3.LFS GlobalTheory.CompanionTheory.LFDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFDual GlobalTheory.CompanionTheory.LFDual.ZRho
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFDual.ZRho.integrable_and_integral_Atau : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (f : F → ℂ) (c : Fˣ →* ℂˣ), Continuous f → (∃ r R : ℝ, 0 < r ∧ ∀ x, f x ≠ 0 → r ≤ (modulus x : ℝ) ∧ (modulus x : ℝ) ≤ R) → IsUnit1 c → ∀ s lam : ℂ, Integrable (Atau f c s lam) (rho F) ∧ ∫ τ, Atau f c s lam τ ∂rho F = kq F * localZeta f c⁻¹ (1 - s - lam) := by sorry
