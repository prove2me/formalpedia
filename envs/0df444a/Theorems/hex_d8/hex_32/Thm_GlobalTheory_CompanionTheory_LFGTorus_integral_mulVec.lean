-- Prove2me | Theorems.hex_d8.hex_32.Thm_GlobalTheory_CompanionTheory_LFGTorus_integral_mulVec
-- name    : GlobalTheory.CompanionTheory.LFGTorus.integral_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:17.128481+00:00
-- url     : https://prove2.me/theorems/d8322d60-e8cc-56f8-8a3f-785ec6f4be4e
-- title:
--   LFGTorus: integral mul Vec
-- statement:
--   The LFGTorus construction uses the integral mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalTorusIntegralIdentity.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalTorusIntegralIdentity.lean#L37-L46

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_98.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalTorusIntegralIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFGTorus
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFGTorus.integral_mulVec (ψ : AddChar F Circle) (h : GL (Fin 2) F) (f : (Fin 2 → F) → ℂ) :
    ∫ x, f ((h : Matrix (Fin 2) (Fin 2) F) *ᵥ x) ∂vol2 ψ =
      mp (GeneralLinearGroup.det h) (-1) * ∫ y, f y ∂vol2 ψ := by sorry
