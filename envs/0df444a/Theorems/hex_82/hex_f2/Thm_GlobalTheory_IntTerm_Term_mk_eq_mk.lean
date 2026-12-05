-- Prove2me | Theorems.hex_82.hex_f2.Thm_GlobalTheory_IntTerm_Term_mk_eq_mk
-- name    : GlobalTheory.IntTerm.Term.mk_eq_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:51:18.036813+00:00
-- url     : https://prove2.me/theorems/82f24fb4-21f7-5163-8c98-6b9aae994c5e
-- title:
--   Term: mk eq mk
-- statement:
--   The Term construction uses the mk eq mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L187-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L187-L192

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

theorem GlobalTheory.IntTerm.Term.mk_eq_mk (hJ : IsUnit J.det) (c : Col σ J P) (hA : admitted σ J T' g c.lat P A) (hB : admitted σ J T' g c.lat P B) :
    mk c A hA = mk c B hB ↔ Move σ J c.lat P A B := by sorry
