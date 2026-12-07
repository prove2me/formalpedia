-- Prove2me | Theorems.hex_c5.hex_7e.Thm_GlobalTheory_CompanionTheory_SplitGauss_integrable_char_mul
-- name    : GlobalTheory.CompanionTheory.SplitGauss.integrable_char_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:05:25.887214+00:00
-- url     : https://prove2.me/theorems/c57e07a5-986c-59a2-abf9-49a3dcc415db
-- title:
--   Split Gauss: integrable char mul
-- statement:
--   The Split Gauss construction uses the integrable char mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCharMul.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCharMul.lean#L33-L37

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

theorem GlobalTheory.CompanionTheory.SplitGauss.integrable_char_mul {χ : AddChar F Circle} (hχ : Continuous χ) {ν : Measure (F × F)}
    {k : F × F → F} (hk : Continuous k) {h : F × F → ℂ} (hh : Integrable h ν) :
    Integrable (fun u => (χ (k u) : ℂ) * h u) ν := by sorry
