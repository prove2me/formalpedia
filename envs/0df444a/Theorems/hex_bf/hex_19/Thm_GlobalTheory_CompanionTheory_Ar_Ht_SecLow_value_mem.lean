-- Prove2me | Theorems.hex_bf.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_value_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.SecLow.value_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:43:40.252937+00:00
-- url     : https://prove2.me/theorems/bf192753-a66e-4658-b83d-80c70e5856b1
-- title:
--   Sec Low: value mem
-- statement:
--   The Sec Low construction uses the value mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightLowerBoundChartNorm.lean#L59-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightLowerBoundChartNorm.lean#L59-L117

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.SecLow
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp
  GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Ht.SecLow.value_mem {L : Type} [Field L] (O : ValuationSubring L) (y : (Σ k, ι k) → Ω) (a : K → ℤ) (τ : ℕ) (s : Ω)
    (hs : s ∈ chartLatNm y a τ) (z : (Σ k, ι k) → L) (hz : z ∈ ptsOver L (mCoordIdeal y)) (c : ∀ k, ι k)
    (hzc : ∀ k, z ⟨k, c k⟩ ≠ 0) (hO : ∀ p : Σ k, ι k, z p / z ⟨p.1, c p.1⟩ ∈ O) {v : L}
    (hv : HasVal y (fun k => (τ : ℤ) * a k) s z v) :
    v * ∏ k, z ⟨k, c k⟩ ^ (-((τ : ℤ) * a k)) ∈ O := by sorry
