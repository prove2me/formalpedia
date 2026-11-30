-- Prove2me | Theorems.hex_9d.hex_db.Thm_Formalism_L2_Col_glm_lamGen
-- name    : Formalism.L2.Col.glm_lamGen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:23:54.559662+00:00
-- url     : https://prove2.me/theorems/9ddbddfa-c4c2-45c9-a732-c45cdd871357
-- title:
--   Col: glm lam Gen
-- statement:
--   The Col construction uses the glm lam Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L216-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L216-L263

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

theorem Formalism.L2.Col.glm_lamGen (e : κ ≃+* k') (σ₀ : K →+* ℂ) (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) {a t j skip : ℕ} (S : Finset ℕ)
    (ht : 0 < t) (hn : a + j * t ≤ n) (hS : ∀ x, x + 1 < a → (x ∈ S ↔ x + 1 ≠ skip))
    (M : ↥(uniUT n κ a (List.replicate j t))) :
    σ₀ ((lamGen ψ χ n a (List.replicate j t) S M : Kˣ) : K) =
      Formalism.L2.Forms.lamJ (glmPsi e σ₀ ψ) (fun s => glmChi e σ₀ (χ s)) a t j skip ((M.1 : Matrix (Fin n) (Fin n) κ).map e) := by sorry
