-- Prove2me | Theorems.hex_5f.hex_21.Thm_GlobalTheory_CompanionTheory_RSNonvanish_Av_mul
-- name    : GlobalTheory.CompanionTheory.RSNonvanish.Av_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:54.962485+00:00
-- url     : https://prove2.me/theorems/5f21b0ed-6081-53c1-bc66-7fa34e3169c2
-- title:
--   RSNonvanish: Av mul
-- statement:
--   The RSNonvanish construction uses the Av mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L117-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L117-L152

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

theorem GlobalTheory.CompanionTheory.RSNonvanish.Av_mul {ψ : AddChar F Circle} {ω : Fˣ →* ℂˣ} (hω : ∀ z, ‖((ω z : ℂˣ) : ℂ)‖ = 1)
    {W W' : GL (Fin 2) F → ℂ} (hW : Law ψ ω W) (hW' : Law ψ ω W') (c : Fˣ →* ℂˣ) (s : ℂ) (n : F)
    (b d : Fˣ) (hbd : ord ((b * d⁻¹ : Fˣ) : F) = 0) (k : GL (Fin 2) F)
    (hk : ∀ g, W (g * k) = W g) (hk' : ∀ g, W' (g * k) = W' g) :
    Av W W' c s (uni2 n * dg2 b d * k) = (((c (b * d⁻¹))⁻¹ : ℂˣ) : ℂ) * Av W W' c s 1 := by sorry
