-- Prove2me | Theorems.hex_d1.hex_98.Thm_GlobalTheory_CompanionTheory_SplitSmooth_uni_fix
-- name    : GlobalTheory.CompanionTheory.SplitSmooth.uni_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:38:22.346944+00:00
-- url     : https://prove2.me/theorems/d198c947-4d4f-5381-8b58-5aac123c5268
-- title:
--   Split Smooth: uni fix
-- statement:
--   The Split Smooth construction uses the uni fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitSmoothnessHypothesis.lean#L128-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitSmoothnessHypothesis.lean#L128-L145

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

theorem GlobalTheory.CompanionTheory.SplitSmooth.uni_fix {χ : AddChar F Circle} (hχ : Continuous χ) (hχ1 : χ ≠ 1) (c₁ : Fˣ →* ℂˣ)
    {Ψ : F × F → ℂ} (hΨ : Ψ ∈ SBE (F × F)) :
    ∀ᶠ b : F in 𝓝 0, piS χ c₁ (uni2 b) Ψ = Ψ := by sorry
