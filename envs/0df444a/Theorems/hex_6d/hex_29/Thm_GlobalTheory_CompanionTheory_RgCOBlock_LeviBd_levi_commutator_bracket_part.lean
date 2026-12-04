-- Prove2me | Theorems.hex_6d.hex_29.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_levi_commutator_bracket_part
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.levi_commutator_bracket_part
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:03:41.498421+00:00
-- url     : https://prove2.me/theorems/6d29eb41-8816-53ef-bec2-b06902ffd498
-- title:
--   Levi Bd: levi commutator bracket part
-- statement:
--   The Levi Bd construction uses the levi commutator bracket part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L152-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L152-L161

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

theorem GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.levi_commutator_bracket_part (E : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) :
    (lF E p q * S2 n V - S2 n V * lF E p q : Module.End ℂ (Cn n V)) =
      ∑ a : Pos n, ∑ b : Pos n, ∑ m : Pos n, Dc p q a b m • Wt3 V a b m := by sorry
