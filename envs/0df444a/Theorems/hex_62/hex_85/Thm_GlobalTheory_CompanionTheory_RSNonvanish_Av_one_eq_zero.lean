-- Prove2me | Theorems.hex_62.hex_85.Thm_GlobalTheory_CompanionTheory_RSNonvanish_Av_one_eq_zero
-- name    : GlobalTheory.CompanionTheory.RSNonvanish.Av_one_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:36.511117+00:00
-- url     : https://prove2.me/theorems/6285cba1-bcc7-53f0-94a7-0e12740d7ac2
-- title:
--   RSNonvanish: Av one eq zero
-- statement:
--   The RSNonvanish construction uses the Av one eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L339-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L339-L375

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

theorem GlobalTheory.CompanionTheory.RSNonvanish.Av_one_eq_zero [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
    (m : Measure (integralGL F 2)) [m.IsHaarMeasure] [IsProbabilityMeasure m]
    {ψ : AddChar F Circle} {ω : Fˣ →* ℂˣ} (hω : ∀ z, ‖((ω z : ℂˣ) : ℂ)‖ = 1)
    {W W' : GL (Fin 2) F → ℂ} (hW : Law ψ ω W) (hW' : Law ψ ω W') {c : Fˣ →* ℂˣ} (s : ℂ) {L : ℤ}
    (hL : 1 ≤ L) (hc : ∀ u ∈ (SU L : Set Fˣ), c u = 1)
    (hk : ∀ γ ∈ valBall F L, ∀ g, W (g * low γ) = W g)
    (hk' : ∀ γ ∈ valBall F L, ∀ g, W' (g * low γ) = W' g)
    (hZ : Zv m W W' (boxI L) c s = 0) : Av W W' c s 1 = 0 := by sorry
