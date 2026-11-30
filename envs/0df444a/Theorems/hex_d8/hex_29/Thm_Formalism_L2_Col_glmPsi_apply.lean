-- Prove2me | Theorems.hex_d8.hex_29.Thm_Formalism_L2_Col_glmPsi_apply
-- name    : Formalism.L2.Col.glmPsi_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:14:47.530621+00:00
-- url     : https://prove2.me/theorems/d8295ef2-7698-4faf-bb0b-df7ea711d73a
-- title:
--   Col: glm Psi apply
-- statement:
--   The Col construction uses the glm Psi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L137-L139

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
variable {κ k' K : Type} [CommRing κ] [Field k'] [Field K] {n : ℕ}

theorem Formalism.L2.Col.glmPsi_apply (e : κ ≃+* k') (σ₀ : K →+* ℂ) (ψ : AddChar κ K) (x : κ) : glmPsi e σ₀ ψ (e x) = σ₀ (ψ x) := by sorry
