-- Prove2me | Theorems.hex_bf.hex_85.Thm_Formalism_L2_Col_glm_mem_fixCol
-- name    : Formalism.L2.Col.glm_mem_fixCol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:14:06.202478+00:00
-- url     : https://prove2.me/theorems/bf855398-81c0-59ee-a0ef-958f5cf48f5e
-- title:
--   Col: glm mem fix Col
-- statement:
--   The Col construction uses the glm mem fix Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L49-L57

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

theorem Formalism.L2.Col.glm_mem_fixCol (c : ℕ) (M : GL (Fin n) κ) :
    M ∈ fixCol n κ c ↔ ∀ x y : Fin n, (y : ℕ) = c → (M : Matrix (Fin n) (Fin n) κ) x y = if x = y then 1 else 0 := by sorry
