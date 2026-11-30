-- Prove2me | Theorems.hex_ab.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_chart_bound
-- name    : GlobalTheory.CompanionTheory.Ar.ArchBd.chart_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:53:51.199126+00:00
-- url     : https://prove2.me/theorems/ab99f739-b30b-41aa-8d3e-bda7b43a57bb
-- title:
--   Arch Bd: chart bound
-- statement:
--   The Arch Bd construction uses the chart bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBound.lean#L156-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBound.lean#L156-L203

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

theorem GlobalTheory.CompanionTheory.Ar.ArchBd.chart_bound {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (a : K → ℤ) (q m : ℕ) (u : Ω) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (hI : (m : Ω) * u ^ q * ∏ k, y ⟨k, c k⟩ ^ (-((q : ℤ) * a k)) ∈ integralClosure (chartRingZ y c) Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : (Σ k, ι k) → ℂ, (∀ k, z ⟨k, c k⟩ ≠ 0) → (∀ p, ‖z p‖ ≤ ‖z ⟨p.1, c p.1⟩‖) →
      (∀ f ∈ mCoordIdeal y, aeval z f = 0) → ∀ val : ℂ, HasVal y a u z val →
        ‖(m : ℂ) * val ^ q * ∏ k, z ⟨k, c k⟩ ^ (-((q : ℤ) * a k))‖ ≤ B := by sorry
