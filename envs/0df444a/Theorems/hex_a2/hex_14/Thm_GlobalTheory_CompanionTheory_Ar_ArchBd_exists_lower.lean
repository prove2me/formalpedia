-- Prove2me | Theorems.hex_a2.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_exists_lower
-- name    : GlobalTheory.CompanionTheory.Ar.ArchBd.exists_lower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:53:29.811133+00:00
-- url     : https://prove2.me/theorems/a214e669-44a6-5d46-a586-6bbdba737d58
-- title:
--   Arch Bd: exists lower
-- statement:
--   The Arch Bd construction uses the exists lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBound.lean#L205-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBound.lean#L205-L228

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

theorem GlobalTheory.CompanionTheory.Ar.ArchBd.exists_lower (A : HermLine ι) (hA : IsSmoothHerm A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : (Σ k, ι k) → ℂ, (∀ p, ‖w p‖ ≤ 1) → (∀ k, ∃ i, ‖w ⟨k, i⟩‖ = 1) → δ ≤ A.h w := by sorry
