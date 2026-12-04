-- Prove2me | Theorems.hex_b1.hex_bb.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_adC_eq
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.adC_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:40:44.553279+00:00
-- url     : https://prove2.me/theorems/b1bbafd4-a741-530f-a9d7-cc9b8f604b40
-- title:
--   Levi Bd: ad C eq
-- statement:
--   The Levi Bd construction uses the ad C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L206-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L206-L208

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
variable {lev : Fin n → ℕ} {p q : Fin n}

theorem GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.adC_eq (p q : Fin n) (i k : Pos n) : adC p q i k =
    (if q = i.1.1 ∧ k.1.1 = p ∧ k.1.2 = i.1.2 then 1 else 0) - (if i.1.2 = p ∧ k.1.1 = i.1.1 ∧ k.1.2 = q then 1 else 0) := by sorry
