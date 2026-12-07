-- Prove2me | Theorems.hex_62.hex_2a.Thm_GlobalTheory_CompanionTheory_SplitSmooth_lo_fix
-- name    : GlobalTheory.CompanionTheory.SplitSmooth.lo_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:39:38.170072+00:00
-- url     : https://prove2.me/theorems/622ade38-a470-55eb-a209-61b1d93dd641
-- title:
--   Split Smooth: lo fix
-- statement:
--   The Split Smooth construction uses the lo fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitSmoothnessHypothesis.lean#L156-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitSmoothnessHypothesis.lean#L156-L164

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

theorem GlobalTheory.CompanionTheory.SplitSmooth.lo_fix [CharZero F] {χ : AddChar F Circle} (hχ : Continuous χ) (hχ1 : χ ≠ 1) (c₁ : Fˣ →* ℂˣ)
    {Φ : F × F → ℂ} (hΦ : Φ ∈ SBE (F × F)) :
    ∀ᶠ t : F in 𝓝 0, piS χ c₁ (lo t) Φ = Φ := by sorry
