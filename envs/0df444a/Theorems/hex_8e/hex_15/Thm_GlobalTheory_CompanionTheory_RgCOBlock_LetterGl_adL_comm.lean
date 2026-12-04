-- Prove2me | Theorems.hex_8e.hex_15.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LetterGl_adL_comm
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.LetterGl.adL_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:05:48.429976+00:00
-- url     : https://prove2.me/theorems/8e15af3d-2bb6-5cab-900a-808e6a17742a
-- title:
--   Letter Gl: ad L comm
-- statement:
--   The Letter Gl construction uses the ad L comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionIsGlRepresentation.lean#L57-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionIsGlRepresentation.lean#L57-L81

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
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

theorem GlobalTheory.CompanionTheory.RgCOBlock.LetterGl.adL_comm (p q r v : Fin n) :
    (adL p q * adL r v - adL r v * adL p q : Module.End ℂ (Cn n V)) =
      ∑ i : Pos n, ∑ l : Pos n,
        (∑ k : Pos n, (adC r v i k * adC p q k l - adC p q i k * adC r v k l)) • (cre l * ann i) := by sorry
