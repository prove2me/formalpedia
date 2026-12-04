-- Prove2me | Theorems.hex_d5.hex_2d.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LetterGl_mat_id
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.LetterGl.mat_id
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:48:35.795548+00:00
-- url     : https://prove2.me/theorems/d52d9b66-1e15-52fa-8ae0-e82f1e7c0e18
-- title:
--   Letter Gl: mat id
-- statement:
--   The Letter Gl construction uses the mat id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionIsGlRepresentation.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionIsGlRepresentation.lean#L128-L137

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_30.hex_68.Thm_GlobalTheory_CompanionTheory_FarReg_BdProd_adL_cre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock GlobalTheory.CompanionTheory.RgCOBlock.LetterGl
open Finset
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos Cn ann cre lift)
open CompanionTheory.RgExh.U
open GlobalTheory.CompanionTheory.FarReg.BdProd (adL_cre)
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.RgCOBlock.LetterGl.mat_id {lev : Fin n → ℕ} (hm : Monotone lev) {p q r v : Fin n} (hpq : lev p = lev q) (hrv : lev r = lev v)
    {i : Pos n} (hi : inU lev i) (l : Pos n) :
    ∑ k : Pos n, (adC r v i k * adC p q k l - adC p q i k * adC r v k l) =
      (if q = r then adC p v i l else 0) - (if v = p then adC r q i l else 0) := by sorry
