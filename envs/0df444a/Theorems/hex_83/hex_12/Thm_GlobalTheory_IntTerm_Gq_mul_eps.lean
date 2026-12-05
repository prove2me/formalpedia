-- Prove2me | Theorems.hex_83.hex_12.Thm_GlobalTheory_IntTerm_Gq_mul_eps
-- name    : GlobalTheory.IntTerm.Gq_mul_eps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:12:51.076841+00:00
-- url     : https://prove2.me/theorems/8312beff-8880-5c6d-9115-78f12b889cc3
-- title:
--   Int Term: Gq mul eps
-- statement:
--   The Int Term construction uses the Gq mul eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L143-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L143-L154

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
omit [NumberField E]

theorem GlobalTheory.IntTerm.Gq_mul_eps (T T' : E) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    Gq σ T T' (Z * eps E r) = Gq σ T T' Z := by sorry
