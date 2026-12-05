-- Prove2me | Theorems.hex_90.hex_b1.Thm_GlobalTheory_IntTerm_Term_algebraMap_GF
-- name    : GlobalTheory.IntTerm.Term.algebraMap_GF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:48:40.718355+00:00
-- url     : https://prove2.me/theorems/90b1740f-1c47-5682-904e-9bdf114dcbd0
-- title:
--   Term: algebra Map GF
-- statement:
--   The Term construction uses the algebra Map GF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L263-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L263-L266

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.IntTerm.Term.algebraMap_GF (F : Type) [Field F] [Algebra F E] (hσ : ∀ x, σ (σ x) = x)
    (hF : ∀ x, σ x = x → x ∈ (algebraMap F E).range) (hP : IsFrame σ J T P) (hT : σ T = T) (hT' : σ T' = T') :
    algebraMap F E (t.GF F) = t.G := by sorry
