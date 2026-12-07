-- Prove2me | Theorems.hex_a9.hex_3f.Thm_GlobalTheory_CompanionTheory_RSNonvanish_sec_Av
-- name    : GlobalTheory.CompanionTheory.RSNonvanish.sec_Av
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:40.827478+00:00
-- url     : https://prove2.me/theorems/a93f4748-1f8a-5612-b5cc-029691628981
-- title:
--   RSNonvanish: sec Av
-- statement:
--   The RSNonvanish construction uses the sec Av property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L315-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L315-L337

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a7.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSNonvanish
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSNonvanish.sec_Av {ψ : AddChar F Circle} {ω : Fˣ →* ℂˣ} (hω : ∀ z, ‖((ω z : ℂˣ) : ℂ)‖ = 1)
    {W W' : GL (Fin 2) F → ℂ} (hW : Law ψ ω W) (hW' : Law ψ ω W') {c : Fˣ →* ℂˣ} (s : ℂ) {L : ℤ}
    (hL : 1 ≤ L) (hc : ∀ u ∈ (SU L : Set Fˣ), c u = 1)
    (hk : ∀ γ ∈ valBall F L, ∀ g, W (g * low γ) = W g)
    (hk' : ∀ γ ∈ valBall F L, ∀ g, W' (g * low γ) = W' g)
    {κ : GL (Fin 2) F} (hκ : κ ∈ integralGL F 2) (hy : κ 1 0 ∈ valBall F L) :
    GodementSectionLocal.localSection c c⁻¹ s (boxI L) κ * Av W W' c s κ =
      ((multHaar F).real (SU L) : ℂ) * Av W W' c s 1 := by sorry
