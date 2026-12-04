-- Prove2me | Theorems.hex_59.hex_a6.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_term2
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.term2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:03:29.901688+00:00
-- url     : https://prove2.me/theorems/59a6fcb8-df8a-5a4f-b091-6453d162af2e
-- title:
--   Levi Bd: term2
-- statement:
--   The Levi Bd construction uses the term2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L116-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L116-L123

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

theorem GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.term2 (E : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) (i j k : Pos n) :
    (lF E p q * Wt3 V i j k - Wt3 V i j k * lF E p q : Module.End ℂ (Cn n V)) =
      ∑ m : Pos n, adC p q k m • Wt3 V i j m - ∑ l : Pos n, adC p q l j • Wt3 V i l k -
        ∑ l : Pos n, adC p q l i • Wt3 V l j k := by sorry
