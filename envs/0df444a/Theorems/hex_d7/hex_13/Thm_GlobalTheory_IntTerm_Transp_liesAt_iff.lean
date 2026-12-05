-- Prove2me | Theorems.hex_d7.hex_13.Thm_GlobalTheory_IntTerm_Transp_liesAt_iff
-- name    : GlobalTheory.IntTerm.Transp.liesAt_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:59:15.704649+00:00
-- url     : https://prove2.me/theorems/d7137654-e70d-54b8-9d79-f055484dfa08
-- title:
--   Transp: lies At iff
-- statement:
--   The Transp construction uses the lies At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PrimInIffSubsingleton.lean#L310-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PrimInIffSubsingleton.lean#L310-L314

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r g : ℕ} {J s : Matrix (Fin n) (Fin n) E}
  {P P' A B C : Matrix (Fin n) (Fin (r + 1)) E} {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Λ Λ' Λ'' M : Submodule (𝓞 E) (Fin n → E)} {T T' : E}

theorem GlobalTheory.IntTerm.Transp.liesAt_iff (hJ : IsUnit J.det) (h : Transp σ J P Λ A Λ' B) (w : Formalism.MainNotions.S.Point E (r + 1)) :
    LiesAt w (pairM σ J B P) ↔ LiesAt w (pairM σ J A P) := by sorry
