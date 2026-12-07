-- Prove2me | Theorems.hex_4a.hex_c4.Thm_GlobalTheory_CompanionTheory_LFHolP_whit_int
-- name    : GlobalTheory.CompanionTheory.LFHolP.whit_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:48:14.233312+00:00
-- url     : https://prove2.me/theorems/4ac49bc0-da3e-5992-80b2-1e650177fe15
-- title:
--   LFHol P: whit int
-- statement:
--   The LFHol P construction uses the whit int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHolomorphyInParameter.lean#L229-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHolomorphyInParameter.lean#L229-L317

import Mathlib
import Definitions.hex_5f.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_FComb
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_5e.hex_cd.Def_GroundTheory_AutomorphicForms_GL2_InnerProductParamHolo
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
import Definitions.hex_98.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalTorusIntegralIdentity
import Definitions.hex_be.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierTransformIdentity
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_55.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaRegionMeasureBound
import Definitions.hex_57.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedShellFormula
import Definitions.hex_b3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerIwasawaGrowthBound
import Definitions.hex_d8.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricSumBelowThreshold
import Definitions.hex_6d.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableZFOfBound
import Definitions.hex_08.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHolomorphyInParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Filter Topology
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFHolP
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFHolP.whit_int : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle) (ν : Fˣ →* ℂˣ) (V' : Submodule ℂ (GL (Fin 2) F → ℂ)), Ad3.WhittakerModelGL2 ψ ν ν⁻¹ V' → ∀ W' ∈ V', ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : F) (b₁ b₂ : Fˣ), ∀ κ ∈ GLnLocal.integralGL F 2, Integrable (fun a : Fˣ => ‖W' (Ad3.dg2 a 1 * (Ad3.uni2 x * Ad3.dg2 b₁ b₂ * κ))‖ * (modulus (a : F) : ℝ) ^ (σ - 1 / 2)) (multHaar F) ∧ ∫ a : Fˣ, ‖W' (Ad3.dg2 a 1 * (Ad3.uni2 x * Ad3.dg2 b₁ b₂ * κ))‖ * (modulus (a : F) : ℝ) ^ (σ - 1 / 2) ∂multHaar F ≤ C * ((modulus (b₁ : F) : ℝ) / (modulus (b₂ : F) : ℝ)) ^ (1 / 2 - σ) := by sorry
