-- Prove2me | Theorems.hex_ad.hex_5d.Thm_GlobalTheory_IntTerm_LiesAt_Gq_eq
-- name    : GlobalTheory.IntTerm.LiesAt.Gq_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:47:33.69319+00:00
-- url     : https://prove2.me/theorems/ad5dfc1b-326a-59d1-a40f-85890ebe92be
-- title:
--   Lies At: Gq eq
-- statement:
--   The Lies At construction uses the Gq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L158-L161

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_3d.hex_bd.Thm_GlobalTheory_IntTerm_Transp_Gq_eq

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

theorem GlobalTheory.IntTerm.LiesAt.Gq_eq {w : Formalism.MainNotions.S.Point E (r + 1)} {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E} (h : LiesAt w Z)
    (T T' : E) : Gq σ T T' (Formalism.MainNotions.S.ptMat w) = Gq σ T T' Z := by sorry
