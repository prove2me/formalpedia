-- Prove2me | Theorems.hex_9e.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_hasVal_mul_pow
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.SecLow.hasVal_mul_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:40:51.518444+00:00
-- url     : https://prove2.me/theorems/9e68a742-3d13-57b1-8f3c-8853b221cfe0
-- title:
--   Sec Low: has Val mul pow
-- statement:
--   The Sec Low construction uses the has Val mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightLowerBoundChartNorm.lean#L152-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightLowerBoundChartNorm.lean#L152-L163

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
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.Ar.Ht.SecLow.hasVal_mul_pow (y : (Σ k, ι k) → Ω) (a : K → ℤ) (u : Ω) (q m : ℕ) {𝕜 : Type} [Field 𝕜]
    (z : (Σ k, ι k) → 𝕜) {val : 𝕜} (hv : HasVal y a u z val) :
    HasVal y (fun k => (q : ℤ) * a k) ((m : Ω) * u ^ q) z ((m : 𝕜) * val ^ q) := by sorry
