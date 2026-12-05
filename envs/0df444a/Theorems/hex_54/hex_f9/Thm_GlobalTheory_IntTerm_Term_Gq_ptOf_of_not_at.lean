-- Prove2me | Theorems.hex_54.hex_f9.Thm_GlobalTheory_IntTerm_Term_Gq_ptOf_of_not_at
-- name    : GlobalTheory.IntTerm.Term.Gq_ptOf_of_not_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:14:04.390871+00:00
-- url     : https://prove2.me/theorems/54f9bc77-58f1-5c0f-a634-6de19504d48b
-- title:
--   Term: Gq pt Of of not at
-- statement:
--   The Term construction uses the Gq pt Of of not at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L301-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L301-L303

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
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
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
open GlobalTheory.IntTerm.Term
variable (t : Term σ J T' g P)
variable {t}
variable (t)

theorem GlobalTheory.IntTerm.Term.Gq_ptOf_of_not_at (hP : IsFrame σ J T P) {ζ : E} (hζ : ζ ≠ 0) (h : ζ * σ ζ = T * T')
    (k : ¬ ∃ w, t.At w) : Gq σ T T' (Formalism.MainNotions.S.ptMat t.ptOf) = 0 := by sorry
