-- Prove2me | Theorems.hex_4a.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_exists_locRing_val
-- name    : GlobalTheory.CompanionTheory.Ar.LocVal.exists_locRing_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:49:45.74432+00:00
-- url     : https://prove2.me/theorems/4a9a2c4b-533e-4a04-8e71-1691da6f0f6b
-- title:
--   Loc Val: exists loc Ring val
-- statement:
--   The Loc Val construction uses the exists loc Ring val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean#L254-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean#L254-L281

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocVal
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (w : (Σ k, ι k) → ℂ)
variable {y w}

theorem GlobalTheory.CompanionTheory.Ar.LocVal.exists_locRing_val (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type)
    [Field Ω] (y : (Σ k, ι k) → Ω) (w : (Σ k, ι k) → ℂ)
    (hw : w ∈ Small.ptsOver ℂ (mCoordIdeal y)) :
    ∃ (W : Subring Ω) (φ : W →+* ℂ), (∀ a : W, φ a ≠ 0 → IsUnit a) ∧
      (∀ (k : K) (c e : ι k), w ⟨k, c⟩ ≠ 0 →
        ∃ h : y ⟨k, e⟩ / y ⟨k, c⟩ ∈ W, φ ⟨_, h⟩ * w ⟨k, c⟩ = w ⟨k, e⟩) ∧
      ∀ (a : K → ℤ) (s : Ω) (v : ℂ) (C : ∀ k, ι k), Small.HasVal y a s w v →
        (∀ k, w ⟨k, C k⟩ ≠ 0) →
        ∃ h : s * ∏ k, y ⟨k, C k⟩ ^ (-a k) ∈ W, φ ⟨_, h⟩ * ∏ k, w ⟨k, C k⟩ ^ a k = v := by sorry
