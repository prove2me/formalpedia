-- Prove2me | Theorems.hex_c5.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_exists_form
-- name    : GlobalTheory.CompanionTheory.Ar.ArchBd.exists_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:53:27.131286+00:00
-- url     : https://prove2.me/theorems/c555347e-6f13-55af-8c28-09f8d55f4cf7
-- title:
--   Arch Bd: exists form
-- statement:
--   The Arch Bd construction uses the exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBound.lean#L26-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBound.lean#L26-L54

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

theorem GlobalTheory.CompanionTheory.Ar.ArchBd.exists_form {F₁ F₂ : Type} [Field F₁] [Field F₂] (y₁ : (Σ k, ι k) → F₁) (y₂ : (Σ k, ι k) → F₂)
    (c : ∀ k, ι k) (h₁ : ∀ k, y₁ ⟨k, c k⟩ ≠ 0) (h₂ : ∀ k, y₂ ⟨k, c k⟩ ≠ 0) (f : MRing ι) :
    ∃ (d : K → ℕ) (G : MRing ι), IsMultiHomog G d ∧
      aeval y₁ G = aeval (chartVec y₁ c) f * ∏ k, y₁ ⟨k, c k⟩ ^ d k ∧
      aeval y₂ G = aeval (chartVec y₂ c) f * ∏ k, y₂ ⟨k, c k⟩ ^ d k := by sorry
