-- Prove2me | Theorems.hex_7c.hex_21.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LetterGl_sum_adC
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.LetterGl.sum_adC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:06:21.668218+00:00
-- url     : https://prove2.me/theorems/7c2121a3-3324-57f0-9887-1c82d6c6ff46
-- title:
--   Letter Gl: sum ad C
-- statement:
--   The Letter Gl construction uses the sum ad C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionIsGlRepresentation.lean#L104-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionIsGlRepresentation.lean#L104-L126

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

theorem GlobalTheory.CompanionTheory.RgCOBlock.LetterGl.sum_adC {lev : Fin n → ℕ} (hm : Monotone lev) {p q : Fin n} (hpq : lev p = lev q) {i : Pos n}
    (hi : inU lev i) (f : Fin n × Fin n → ℂ) :
    ∑ k : Pos n, adC p q i k * f k.1 =
      dl q i.1.1 * f (p, i.1.2) - dl i.1.2 p * f (i.1.1, q) := by sorry
