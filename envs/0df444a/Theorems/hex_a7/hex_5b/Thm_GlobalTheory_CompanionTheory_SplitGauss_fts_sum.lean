-- Prove2me | Theorems.hex_a7.hex_5b.Thm_GlobalTheory_CompanionTheory_SplitGauss_fts_sum
-- name    : GlobalTheory.CompanionTheory.SplitGauss.fts_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:05:27.215733+00:00
-- url     : https://prove2.me/theorems/a75bb2f0-fba0-55a7-8367-7158f6ea0f86
-- title:
--   Split Gauss: fts sum
-- statement:
--   The Split Gauss construction uses the fts sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCharMul.lean#L39-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCharMul.lean#L39-L55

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

theorem GlobalTheory.CompanionTheory.SplitGauss.fts_sum {χ : AddChar F Circle} (hχ : Continuous χ) {n : ℕ} {f g : Fin n → F → ℂ}
    (hf : ∀ i, f i ∈ schwartzBruhat F) (hg : ∀ i, g i ∈ schwartzBruhat F) (u : F × F) :
    FTs χ swapE (muS χ) (fun z => ∑ i, f i z.1 * g i z.2) u =
      ∑ i, localFourier (selfDualMeasure χ) χ (f i) u.2 *
        localFourier (selfDualMeasure χ) χ (g i) u.1 := by sorry
