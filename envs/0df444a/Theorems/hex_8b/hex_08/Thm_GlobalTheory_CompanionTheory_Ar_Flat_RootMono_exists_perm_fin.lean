-- Prove2me | Theorems.hex_8b.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RootMono_exists_perm_fin
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.RootMono.exists_perm_fin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:09:53.768597+00:00
-- url     : https://prove2.me/theorems/8b0808de-d625-5688-aa7d-8fc94f55aae6
-- title:
--   Root Mono: exists perm fin
-- statement:
--   The Root Mono construction uses the exists perm fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArMonoAddSingle.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArMonoAddSingle.lean#L28-L38

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_35.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArMonoAddSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory.CompanionTheory.Ar.Flat.RootMono

theorem GlobalTheory.CompanionTheory.Ar.Flat.RootMono.exists_perm_fin {α : Type*} [DecidableEq α] {l₁ l₂ : List α} (h : l₁.Perm l₂) {n : ℕ} (hn : l₁.length = n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (i : Fin n) (h₁ : (i : ℕ) < l₁.length) (h₂ : (σ i : ℕ) < l₂.length),
      l₂[(σ i : ℕ)] = l₁[(i : ℕ)] := by sorry
