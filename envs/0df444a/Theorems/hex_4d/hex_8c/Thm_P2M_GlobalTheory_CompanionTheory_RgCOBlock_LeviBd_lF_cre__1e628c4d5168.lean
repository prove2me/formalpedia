-- Prove2me | Theorems.hex_4d.hex_8c.Thm_P2M_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_lF_cre__1e628c4d5168
-- name    : P2M_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_lF_cre__1e628c4d5168
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:31:50.969433+00:00
-- url     : https://prove2.me/theorems/4d8c42f3-2ba0-5e42-ae30-526f41fad0e8
-- title:
--   P2 M Global Theory Companion Theory Rg COBlock Levi Bd l F cre  1e628c4d5168: P2 M Global Theory Companion Theory Rg COBlock Levi Bd l F cre  1e628c4d5168
-- statement:
--   The P2 M Global Theory Companion Theory Rg COBlock Levi Bd l F cre  1e628c4d5168 construction uses the P2 M Global Theory Companion Theory Rg COBlock Levi Bd l F cre  1e628c4d5168 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L82-L85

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

theorem P2M_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_lF_cre__1e628c4d5168 (E : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) (l : Pos n) :
    (lF E p q * cre l - cre l * lF E p q : Module.End ℂ (Cn n V)) = ∑ k : Pos n, adC p q l k • cre k := by sorry

alias «GlobalTheory».«CompanionTheory».«RgCOBlock».«LeviBd».«lF_cre'» := P2M_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_lF_cre__1e628c4d5168
