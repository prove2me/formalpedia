-- Prove2me | Theorems.hex_86.hex_43.Thm_GlobalTheory_CompanionTheory_RankinKernel_lintegral_pi_Kc
-- name    : GlobalTheory.CompanionTheory.RankinKernel.lintegral_pi_Kc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:13.881729+00:00
-- url     : https://prove2.me/theorems/8643f280-2964-56ec-a1d5-5be25451f26f
-- title:
--   Rankin Kernel: lintegral pi Kc
-- statement:
--   The Rankin Kernel construction uses the lintegral pi Kc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L364-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L364-L369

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

theorem GlobalTheory.CompanionTheory.RankinKernel.lintegral_pi_Kc (ρ : Measure F) [SigmaFinite ρ] (σ : ℝ) :
    ∫⁻ p : (Fin 2 → F) × (Fin 2 → F), Kc σ ((p.1 0, p.1 1), (p.2 0, p.2 1))
        ∂(Measure.pi fun _ : Fin 2 => ρ).prod (Measure.pi fun _ : Fin 2 => ρ) =
      ∫⁻ q, Kc σ q ∂(ρ.prod ρ).prod (ρ.prod ρ) := by sorry
