-- Prove2me | Theorems.hex_b1.hex_cb.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_levi_commutator_linear_part
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.levi_commutator_linear_part
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:03:36.707102+00:00
-- url     : https://prove2.me/theorems/b1cb92cc-80c5-5f9a-bff4-c6a939bede34
-- title:
--   Levi Bd: levi commutator linear part
-- statement:
--   The Levi Bd construction uses the levi commutator linear part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L163-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L163-L187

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

theorem GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.levi_commutator_linear_part (E : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) :
    (lF E p q * S1 E - S1 E * lF E p q : Module.End ℂ (Cn n V)) =
      ∑ l : Pos n, (lift n (E p q * E l.1.1 l.1.2 - E l.1.1 l.1.2 * E p q - ∑ k : Pos n, adC p q l k • E k.1.1 k.1.2) :
        Module.End ℂ (Cn n V)) * ann l := by sorry
