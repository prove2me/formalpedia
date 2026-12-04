-- Prove2me | Theorems.hex_c1.hex_cb.Thm_Formalism_L2_Col_lamJsym_eq_lamSym
-- name    : Formalism.L2.Col.lamJsym_eq_lamSym
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:46:28.404097+00:00
-- url     : https://prove2.me/theorems/c1cb2bf8-3416-5c09-8ae5-bdadfb3e7df0
-- title:
--   Col: lam Jsym eq lam Sym
-- statement:
--   The Col construction uses the lam Jsym eq lam Sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L210-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L210-L235

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {κ : Type} [CommRing κ] {k' : Type} [Field k'] {K : Type} [Field K]

theorem Formalism.L2.Col.lamJsym_eq_lamSym (e : κ ≃+* k') (σ₀ : K →+* ℂ) (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) {n k rS t j : ℕ} (ht : 0 < t)
    (hn : k + 2 * rS + 1 + j * t ≤ n) (h : k + 2 * rS + 1 ≤ n) (M : ↥(HJsym κ n k (k + 2 * rS + 1) t j rS h)) :
    σ₀ ((lamJsym ψ χ n k (k + 2 * rS + 1) t j rS h M : Kˣ) : K) =
      Formalism.L2.Forms.lamSym (glmPsi e σ₀ ψ) (fun s => glmChi e σ₀ (χ s)) k rS t j ((M.1 : Matrix (Fin n) (Fin n) κ).map e) := by sorry
