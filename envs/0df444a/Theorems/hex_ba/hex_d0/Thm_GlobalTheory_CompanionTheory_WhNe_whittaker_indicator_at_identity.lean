-- Prove2me | Theorems.hex_ba.hex_d0.Thm_GlobalTheory_CompanionTheory_WhNe_whittaker_indicator_at_identity
-- name    : GlobalTheory.CompanionTheory.WhNe.whittaker_indicator_at_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:29.479913+00:00
-- url     : https://prove2.me/theorems/bad0bd5c-2f60-5d35-9398-2f8b621c3fca
-- title:
--   Wh Ne: whittaker indicator at identity
-- statement:
--   The Wh Ne construction uses the whittaker indicator at identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishing.lean#L112-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishing.lean#L112-L145

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhNe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhNe.whittaker_indicator_at_identity (ψ : AddChar F Circle) (hψ : IsStd ψ) (μ₁ μ₂ : Fˣ →* ℂˣ) {n : ℕ}
    (hker : ∀ h ∈ unitFiltrationUnits F n, (μ₁ h)⁻¹ * μ₂ h = 1) :
    W2 ψ μ₁ μ₂ (pt ((unitSet F n).indicator fun _ => (1 : ℂ))
      ((valBall F 0 : Set F).indicator fun _ => (1 : ℂ))) 1 =
      (((multHaar F).real (unitFiltrationUnits F n : Set Fˣ) : ℝ) : ℂ) := by sorry
