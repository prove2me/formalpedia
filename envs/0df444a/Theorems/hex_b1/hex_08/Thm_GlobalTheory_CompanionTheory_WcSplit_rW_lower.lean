-- Prove2me | Theorems.hex_b1.hex_08.Thm_GlobalTheory_CompanionTheory_WcSplit_rW_lower
-- name    : GlobalTheory.CompanionTheory.WcSplit.rW_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:10.089523+00:00
-- url     : https://prove2.me/theorems/b1089b7c-8d1c-50d3-8b0a-ccd2a285b809
-- title:
--   Wc Split: r W lower
-- statement:
--   The Wc Split construction uses the r W lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactWhittakerEqGodementLocal.lean#L139-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactWhittakerEqGodementLocal.lean#L139-L205

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_f1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerEqGodementLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WcSplit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WcSplit.rW_lower {χ : AddChar F Circle} (hχ : IsStd χ) {Φ : F × F → ℂ}
    (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) {α β γ δ Δ : F} (hγ : γ ≠ 0)
    (hΔ : Δ = α * δ - β * γ) (hΔ0 : Δ ≠ 0) (u : Fˣ) :
    GL2LocalData.rW χ GL2LocalData.swapE ((selfDualMeasure χ).prod (selfDualMeasure χ)) 1 (α / Δ) β (γ / Δ) δ
                 (fun x => Φ (x * (Δ, 1))) ((u : F), ((u⁻¹ : Fˣ) : F)) =
      mp u 1 * ∫ x, phiW χ Φ ![u * α + u * x * γ, u * β + u * x * δ] * (χ (-x) : ℂ) ∂selfDualMeasure χ := by sorry
