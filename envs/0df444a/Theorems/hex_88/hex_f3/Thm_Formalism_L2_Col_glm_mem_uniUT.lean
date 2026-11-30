-- Prove2me | Theorems.hex_88.hex_f3.Thm_Formalism_L2_Col_glm_mem_uniUT
-- name    : Formalism.L2.Col.glm_mem_uniUT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:59:18.760343+00:00
-- url     : https://prove2.me/theorems/88f39870-b122-47b3-a0e7-a45ff551b4a3
-- title:
--   Col: glm mem uni UT
-- statement:
--   The Col construction uses the glm mem uni UT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L33-L47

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

theorem Formalism.L2.Col.glm_mem_uniUT {a t j : ℕ} (ht : 0 < t) (hn : n ≤ a + j * t + 1) (M : GL (Fin n) κ) :
    M ∈ uniUT n κ a (List.replicate j t) ↔
      (∀ x y : Fin n, blkOf a t y < blkOf a t x → (M : Matrix (Fin n) (Fin n) κ) x y = 0) ∧
      ∀ x : Fin n, (x : ℕ) < a → (M : Matrix (Fin n) (Fin n) κ) x x = 1 := by sorry
