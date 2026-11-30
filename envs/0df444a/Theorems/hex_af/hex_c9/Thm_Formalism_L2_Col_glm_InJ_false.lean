-- Prove2me | Theorems.hex_af.hex_c9.Thm_Formalism_L2_Col_glm_InJ_false
-- name    : Formalism.L2.Col.glm_InJ_false
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:18:55.795724+00:00
-- url     : https://prove2.me/theorems/afc9ee0f-6306-4536-9b52-a8fcc46f7d67
-- title:
--   Col: glm In J false
-- statement:
--   The Col construction uses the glm In J false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L77-L85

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

theorem Formalism.L2.Col.glm_InJ_false {a t j : ℕ} (ht : 0 < t) (hn : n ≤ a + j * t + 1) (fc : ℕ) (M : GL (Fin n) κ) :
    glmInJ a t fc false (M : Matrix (Fin n) (Fin n) κ) ↔ M ∈ uniUT n κ a (List.replicate j t) ⊓ fixCol n κ fc := by sorry
