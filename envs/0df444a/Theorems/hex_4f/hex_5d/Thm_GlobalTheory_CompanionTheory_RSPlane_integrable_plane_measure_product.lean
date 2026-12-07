-- Prove2me | Theorems.hex_4f.hex_5d.Thm_GlobalTheory_CompanionTheory_RSPlane_integrable_plane_measure_product
-- name    : GlobalTheory.CompanionTheory.RSPlane.integrable_plane_measure_product
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:12.435324+00:00
-- url     : https://prove2.me/theorems/4f5d37a5-085a-5bae-9f1f-b5a72998768c
-- title:
--   RSPlane: integrable plane measure product
-- statement:
--   The RSPlane construction uses the integrable plane measure product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergSeventhOfSecond.lean#L130-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergSeventhOfSecond.lean#L130-L136

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_29.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerPureTensorFormula
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_71.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSeventhOfSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R Ad3.SchwartzSpaceL2
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSPlane.integrable_plane_measure_product (ψ : AddChar F Circle) {a b : F → ℂ}
    (ha : Integrable a (selfDualMeasure ψ)) (hb : Integrable b (selfDualMeasure ψ)) :
    Integrable (fun r : Fin 2 → F => a (r 0) * b (r 1)) (m2 ψ) := by sorry
