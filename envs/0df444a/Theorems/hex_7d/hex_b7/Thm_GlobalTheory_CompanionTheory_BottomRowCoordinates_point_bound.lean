-- Prove2me | Theorems.hex_7d.hex_b7.Thm_GlobalTheory_CompanionTheory_BottomRowCoordinates_point_bound
-- name    : GlobalTheory.CompanionTheory.BottomRowCoordinates.point_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:41.440646+00:00
-- url     : https://prove2.me/theorems/7db7c9e8-5926-5825-81ad-16bd11f52b85
-- title:
--   Bottom Row Coordinates: point bound
-- statement:
--   The Bottom Row Coordinates construction uses the point bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergUnfolding.lean#L102-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergUnfolding.lean#L102-L125

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_73.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BottomRowCoordinates

theorem GlobalTheory.CompanionTheory.BottomRowCoordinates.point_bound {H : G2 → ℂ} (hH : Aut H) {M : ℕ} {Cd : ℝ}
    (hCd : ∀ x (a : Jd) (κ : KA), ‖H (uni2 x * dg2 a 1 * κ.1)‖ ≤ Cd * min 1 (md a)⁻¹ ^ M)
    (σ : ℝ) (x : 𝔸[ℚ]) (a z : Jd) (κ : KA) (P : ℝ≥0∞) :
    (‖H (pt x a z κ.1)‖ₑ * ENNReal.ofReal (Dt (pt x a z κ.1) ^ σ)) * P * ENNReal.ofReal (md a)⁻¹ ≤
      (ENNReal.ofReal Cd * ENNReal.ofReal (min 1 (md a)⁻¹ ^ M * md a ^ (σ - 1))) *
        (P * ENNReal.ofReal (md z ^ (2 * σ))) := by sorry
