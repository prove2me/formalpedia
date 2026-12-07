-- Prove2me | Theorems.hex_6b.hex_d9.Thm_GlobalTheory_CompanionTheory_RankinKernel_integrable_Kr
-- name    : GlobalTheory.CompanionTheory.RankinKernel.integrable_Kr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:10.024488+00:00
-- url     : https://prove2.me/theorems/6bd90bf1-6610-5884-bb9d-17e57c058c93
-- title:
--   Rankin Kernel: integrable Kr
-- statement:
--   The Rankin Kernel construction uses the integrable Kr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L371-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L371-L390

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinKernel.integrable_Kr (ψ : AddChar F Circle) {ν c : Fˣ →* ℂˣ} (hν : IsUnit1 ν) (hc : IsUnit1 c)
    {s : ℂ} (hs : Strip s) (n : ℤ) :
    Integrable (fun p : (Fin 2 → F) × (Fin 2 → F) => Kr ν c s p.1 ![0, 1] p.2)
      ((Measure.pi fun _ : Fin 2 => (selfDualMeasure ψ).restrict (valBall F n : Set F)).prod
        (Measure.pi fun _ : Fin 2 => (selfDualMeasure ψ).restrict (valBall F n : Set F))) := by sorry
