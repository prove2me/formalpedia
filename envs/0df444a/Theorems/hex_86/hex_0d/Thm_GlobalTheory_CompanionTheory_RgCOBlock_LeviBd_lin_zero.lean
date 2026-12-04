-- Prove2me | Theorems.hex_86.hex_0d.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_lin_zero
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.lin_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:03:31.890548+00:00
-- url     : https://prove2.me/theorems/860d1769-34bd-59cb-9c7b-6ca0676b39a6
-- title:
--   Levi Bd: lin zero
-- statement:
--   The Levi Bd construction uses the lin zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L338-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L338-L356

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.lin_zero (hm : Monotone lev) (hpq : lev p = lev q) {E : Fin n → Fin n → Module.End ℂ V} (hE : GlRel E)
    {l : Pos n} (hl : inU lev l) :
    E p q * E l.1.1 l.1.2 - E l.1.1 l.1.2 * E p q - ∑ k : Pos n, adC p q l k • E k.1.1 k.1.2 = 0 := by sorry
