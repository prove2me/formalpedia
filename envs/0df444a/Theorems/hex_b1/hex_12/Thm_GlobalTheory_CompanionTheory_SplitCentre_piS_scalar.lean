-- Prove2me | Theorems.hex_b1.hex_12.Thm_GlobalTheory_CompanionTheory_SplitCentre_piS_scalar
-- name    : GlobalTheory.CompanionTheory.SplitCentre.piS_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:29:58.442005+00:00
-- url     : https://prove2.me/theorems/b1122a14-20d9-545c-b936-d1c7ca60e830
-- title:
--   Split Centre: pi S scalar
-- statement:
--   The Split Centre construction uses the pi S scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitCentralCharacterHypothesis.lean#L34-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitCentralCharacterHypothesis.lean#L34-L60

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_cd.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentralCharacterHypothesis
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitCentre
open GlobalTheory.CompanionTheory.SplitRep GlobalTheory.CompanionTheory.SplitPi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitCentre.piS_scalar (χ : AddChar F Circle) (c₁ : Fˣ →* ℂˣ) (a : Fˣ) (Ψ : F × F → ℂ) (x : F × F) :
    piS χ c₁ (dg2 a a) Ψ x =
      ((c₁ a : ℂˣ) : ℂ) * ((c₁ a : ℂˣ) : ℂ) * Ψ ((a : F) * x.1, ((a⁻¹ : Fˣ) : F) * x.2) := by sorry
