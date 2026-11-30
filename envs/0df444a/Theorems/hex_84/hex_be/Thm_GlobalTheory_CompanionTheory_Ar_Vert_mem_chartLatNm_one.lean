-- Prove2me | Theorems.hex_84.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Vert_mem_chartLatNm_one
-- name    : GlobalTheory.CompanionTheory.Ar.Vert.mem_chartLatNm_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:54:51.392024+00:00
-- url     : https://prove2.me/theorems/84bee960-03b5-5556-8a0e-19f0b37c7b9f
-- title:
--   Vert: mem chart Lat Nm one
-- statement:
--   The Vert construction uses the mem chart Lat Nm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean#L217-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean#L217-L223

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Vert
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Vert.mem_chartLatNm_one {y : (Σ k, ι k) → Ω} {a : K → ℤ} {s : Ω}
    (hs : ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → s * ∏ k, y ⟨k, c k⟩ ^ (-(a k)) ∈ chartRingZ y c) :
    s ∈ chartLatNm y a 1 := by sorry
