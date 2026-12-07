-- Prove2me | Theorems.hex_d3.hex_7f.Thm_GlobalTheory_CompanionTheory_GL2LocalData_WRepNProof_rW_n
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.WRepNProof.rW_n
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:24:24.840531+00:00
-- url     : https://prove2.me/theorems/d37f3bcc-5168-5f83-8a8c-a44d97513c70
-- title:
--   WRep NProof: r W n
-- statement:
--   The WRep NProof construction uses the r W n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RWMulN.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RWMulN.lean#L17-L20

import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWMulN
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.WRepNProof
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type} [Field E] [TopologicalSpace E] [MeasurableSpace E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.GL2LocalData.WRepNProof.rW_n (χ : AddChar F Circle) (σ : E ≃ₐ[F] E) (μ : Measure E) (lam : ℂ) (b : F) (Φ : E → ℂ) :
    rWm χ σ μ lam !![1, b; 0, 1] Φ = fun z => (χ (b * Algebra.norm F z) : ℂ) * Φ z := by sorry
