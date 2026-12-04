-- Prove2me | Theorems.hex_93.hex_72.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_reindex
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.reindex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:48:30.87335+00:00
-- url     : https://prove2.me/theorems/9372af5d-1ea8-5827-99e8-2d0abe78bc0b
-- title:
--   Levi Bd: reindex
-- statement:
--   The Levi Bd construction uses the reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L128-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L128-L150

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.reindex {M : Type*} [AddCommGroup M] [Module ℂ M] (c : Pos n → Pos n → Pos n → ℂ) (d : Pos n → Pos n → ℂ)
    (w : Pos n → Pos n → Pos n → M) :
    ∑ i, ∑ j, ∑ k, c i j k • (∑ m, d k m • w i j m - ∑ l, d l j • w i l k - ∑ l, d l i • w l j k) =
      ∑ a, ∑ b, ∑ m, (∑ k, c a b k * d k m - ∑ j, c a j m * d b j - ∑ i, c i b m * d a i) • w a b m := by sorry
