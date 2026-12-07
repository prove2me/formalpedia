-- Prove2me | Theorems.hex_4e.hex_db.Thm_GlobalTheory_CompanionTheory_WeilPsi_weil_whittaker_unipotent_equivariance
-- name    : GlobalTheory.CompanionTheory.WeilPsi.weil_whittaker_unipotent_equivariance
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:06.681856+00:00
-- url     : https://prove2.me/theorems/4edb625e-ffc1-597d-b0fa-f664416c0355
-- title:
--   Weil Psi: weil whittaker unipotent equivariance
-- statement:
--   The Weil Psi construction uses the weil whittaker unipotent equivariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilAdditiveCharacterHypothesis.lean#L65-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilAdditiveCharacterHypothesis.lean#L65-L102

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_1c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilAdditiveCharacterHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilPsi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem GlobalTheory.CompanionTheory.WeilPsi.weil_whittaker_unipotent_equivariance (χ : AddChar F Circle) (σ : E ≃ₐ[F] E) (μE : Measure E) (lam : ℂ) (c : Eˣ →* ℂˣ)
    (Φ : E → ℂ) (x : F) (g : GL (Fin 2) F) :
    Wc χ σ μE lam c Φ (uni2 x * g) = (χ x : ℂ) * Wc χ σ μE lam c Φ g := by sorry
