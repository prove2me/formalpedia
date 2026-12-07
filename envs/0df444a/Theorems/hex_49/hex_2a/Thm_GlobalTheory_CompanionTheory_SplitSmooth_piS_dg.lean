-- Prove2me | Theorems.hex_49.hex_2a.Thm_GlobalTheory_CompanionTheory_SplitSmooth_piS_dg
-- name    : GlobalTheory.CompanionTheory.SplitSmooth.piS_dg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:39:47.307538+00:00
-- url     : https://prove2.me/theorems/492a66f0-bd9f-50b1-ba84-73e0dc8fafb9
-- title:
--   Split Smooth: pi S dg
-- statement:
--   The Split Smooth construction uses the pi S dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitSmoothnessHypothesis.lean#L65-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitSmoothnessHypothesis.lean#L65-L88

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_8b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenKerOfContinuous
import Definitions.hex_81.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitSmoothnessHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitSmooth
open GlobalTheory.CompanionTheory.SplitRep GlobalTheory.CompanionTheory.SplitPi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitSmooth.piS_dg (χ : AddChar F Circle) (c₁ : Fˣ →* ℂˣ) (a d : Fˣ) (Ψ : F × F → ℂ) (z : F × F) :
    piS χ c₁ (dg2 a d) Ψ z = ((c₁ (a * d) : ℂˣ) : ℂ) * mp (a * d) (1 / 2) *
      ((modulus ((d⁻¹ : Fˣ) : F) : ℝ) : ℂ) * Ψ ((a : F) * z.1, ((d⁻¹ : Fˣ) : F) * z.2) := by sorry
