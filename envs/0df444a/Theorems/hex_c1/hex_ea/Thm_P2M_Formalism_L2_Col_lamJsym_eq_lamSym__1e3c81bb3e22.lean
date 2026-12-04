-- Prove2me | Theorems.hex_c1.hex_ea.Thm_P2M_Formalism_L2_Col_lamJsym_eq_lamSym__1e3c81bb3e22
-- name    : P2M_Formalism_L2_Col_lamJsym_eq_lamSym__1e3c81bb3e22
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:20.050012+00:00
-- url     : https://prove2.me/theorems/c1ea470e-ece1-5500-bef4-b66be45a67fb
-- title:
--   P2 M Formalism L2 Col lam Jsym eq lam Sym  1e3c81bb3e22: P2 M Formalism L2 Col lam Jsym eq lam Sym  1e3c81bb3e22
-- statement:
--   The P2 M Formalism L2 Col lam Jsym eq lam Sym  1e3c81bb3e22 construction uses the P2 M Formalism L2 Col lam Jsym eq lam Sym  1e3c81bb3e22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L282-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L282-L288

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

theorem P2M_Formalism_L2_Col_lamJsym_eq_lamSym__1e3c81bb3e22 {κ : Type} [CommRing κ] {k' : Type} [Field k'] {K : Type} [Field K] (e : κ ≃+* k') (σ₀ : K →+* ℂ)
    (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) {n k rS t j r : ℕ} (hr : r = k + 2 * rS + 1) (ht : 0 < t) (hn : r + j * t ≤ n) (h : r ≤ n)
    (M : ↥(HJsym κ n k r t j rS h)) :
    σ₀ ((lamJsym ψ χ n k r t j rS h M : Kˣ) : K) =
      Formalism.L2.Forms.lamSym (glmPsi e σ₀ ψ) (fun s => glmChi e σ₀ (χ s)) k rS t j ((M.1 : Matrix (Fin n) (Fin n) κ).map e) := by sorry

alias «Formalism».«L2».«Col».«lamJsym_eq_lamSym'» := P2M_Formalism_L2_Col_lamJsym_eq_lamSym__1e3c81bb3e22
