-- Prove2me | Theorems.hex_bd.hex_45.Thm_GlobalTheory_CompanionTheory_SplitGauss_right_term
-- name    : GlobalTheory.CompanionTheory.SplitGauss.right_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:05:26.998513+00:00
-- url     : https://prove2.me/theorems/bd45240f-a000-5b6f-9a8c-7055fc5388ad
-- title:
--   Split Gauss: right term
-- statement:
--   The Split Gauss construction uses the right term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCharMul.lean#L85-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCharMul.lean#L85-L106

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_d0.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCharMul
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitGauss
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitGauss.right_term {χ : AddChar F Circle} (hχ : Continuous χ) {a : F} (ha : a ≠ 0) {f g : F → ℂ}
    (hf : f ∈ schwartzBruhat F) (hg : g ∈ schwartzBruhat F) :
    Integrable (fun z : F × F => (χ (-(z.1 * z.2) / a) : ℂ) * (f z.1 * g z.2)) (muS χ) ∧
    ∫ z : F × F, (χ (-(z.1 * z.2) / a) : ℂ) * (f z.1 * g z.2) ∂muS χ =
      ∫ x, f x * localFourier (selfDualMeasure χ) χ g (-x / a) ∂selfDualMeasure χ := by sorry
