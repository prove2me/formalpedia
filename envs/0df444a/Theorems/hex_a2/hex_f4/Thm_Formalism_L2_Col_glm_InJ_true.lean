-- Prove2me | Theorems.hex_a2.hex_f4.Thm_Formalism_L2_Col_glm_InJ_true
-- name    : Formalism.L2.Col.glm_InJ_true
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:45:48.783018+00:00
-- url     : https://prove2.me/theorems/a2f40da2-d55a-5ecc-8437-e1266b24eff6
-- title:
--   Col: glm In J true
-- statement:
--   The Col construction uses the glm In J true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L96-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L96-L124

import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Forms (blkOf entN InJ blkMat)
variable {κ k' : Type} [CommRing κ] [Field k'] {n : ℕ}

theorem Formalism.L2.Col.glm_InJ_true {a t j : ℕ} (ht : 0 < t) (hn : n = a + j * t + 1) (fc : ℕ) (M : GL (Fin n) κ) :
    glmInJ a t fc true (M : Matrix (Fin n) (Fin n) κ) ↔
      M ∈ (uniUT n κ a (List.replicate j t) ⊓ fixCol n κ (a + j * t)) ⊓ fixCol n κ fc := by sorry
