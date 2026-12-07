-- Prove2me | Theorems.hex_93.hex_f6.Thm_GlobalTheory_CompanionTheory_DualHolo_bound_gI
-- name    : GlobalTheory.CompanionTheory.DualHolo.bound_gI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:03.435267+00:00
-- url     : https://prove2.me/theorems/93f6b245-3707-59c8-b378-ac9bfc610cf0
-- title:
--   Dual Holo: bound g I
-- statement:
--   The Dual Holo construction uses the bound g I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnZetaGL3GL2Dual.lean#L93-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnZetaGL3GL2Dual.lean#L93-L149

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_eb.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalfStatement
import Definitions.hex_34.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableModulusPowOnBoundedUnitsStatement
import Definitions.hex_e2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWhittakerIwasawaCoordinatesStatement
import Definitions.hex_cb.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDualRankinSelbergIntegrandStatement
import Definitions.hex_9b.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnZetaGL3GL2Dual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualHolo
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.DualHolo.bound_gI {W : GL (Fin 3) F → ℂ} {W' : GL (Fin 2) F → ℂ} {ε σ C₃ B₃ C₂ : ℝ}
    (hb₃ : ∀ (t₁ t₂ t₃ : Fˣ), ∀ k ∈ GLnLocal.integralGL F 3,
      ‖W (dg t₁ t₂ t₃ * k)‖ ≤ C₃ * (modulus ((t₁ / t₃ : Fˣ) : F) : ℝ) ^ (1 - ε) ∧
      (W (dg t₁ t₂ t₃ * k) ≠ 0 →
        (modulus ((t₁ / t₂ : Fˣ) : F) : ℝ) ≤ B₃ ∧ (modulus ((t₂ / t₃ : Fˣ) : F) : ℝ) ≤ B₃))
    (hb₂ : ∀ (x y : Fˣ), ∀ k ∈ GLnLocal.integralGL F 2,
      ‖W' (dg2 x y * k)‖ ≤ C₂ * (modulus ((x / y : Fˣ) : F) : ℝ) ^ (1 / 2 - ε))
    (p : Fˣ × Fˣ × GL (Fin 2) F) (hp : p.2.2 ∈ GL2LocalData.K2 F) :
    ‖gI W W' p‖ * Real.exp (σ * lI p) ≤ (max C₃ 0 * max C₂ 0) *
      (Set.indicator {a : Fˣ | (modulus (a : F) : ℝ) ≤ B₃} (fun a : Fˣ => (modulus (a : F) : ℝ) ^ (σ - 2 * ε)) p.1 *
      (Set.indicator {a : Fˣ | (modulus (a : F) : ℝ) ≤ B₃} (fun a : Fˣ => (modulus (a : F) : ℝ) ^ (2 * σ - ε)) p.2.1 * 1)) := by sorry
