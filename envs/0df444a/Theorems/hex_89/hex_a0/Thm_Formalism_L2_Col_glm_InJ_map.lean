-- Prove2me | Theorems.hex_89.hex_a0.Thm_Formalism_L2_Col_glm_InJ_map
-- name    : Formalism.L2.Col.glm_InJ_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:04:06.226053+00:00
-- url     : https://prove2.me/theorems/89a02060-a090-418f-b081-38f398a7a372
-- title:
--   Col: glm In J map
-- statement:
--   The Col construction uses the glm In J map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L65-L75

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

theorem Formalism.L2.Col.glm_InJ_map (e : κ ≃+* k') (a t fc : ℕ) (zl : Bool) (M : Matrix (Fin n) (Fin n) κ) :
    InJ a t fc zl (M.map e) ↔ glmInJ a t fc zl M := by sorry
