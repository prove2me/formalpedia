-- Prove2me | Theorems.hex_a6.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_aeval_chart_eq_zero
-- name    : GlobalTheory.CompanionTheory.Ar.ArchBd.aeval_chart_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:53:31.954129+00:00
-- url     : https://prove2.me/theorems/a60fcbf9-9a14-50f0-9c29-c7590a177fc6
-- title:
--   Arch Bd: aeval chart eq zero
-- statement:
--   The Arch Bd construction uses the aeval chart eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBound.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBound.lean#L56-L62

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.ArchBd.aeval_chart_eq_zero {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → ℂ) (c : ∀ k, ι k)
    (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) (hz : ∀ k, z ⟨k, c k⟩ ≠ 0) (hP : ∀ f ∈ mCoordIdeal y, aeval z f = 0)
    (f : MRing ι) (h : aeval (chartVec y c) f = 0) : aeval (chartVec z c) f = 0 := by sorry
