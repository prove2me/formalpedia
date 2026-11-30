-- Prove2me | Theorems.hex_90.hex_bc.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_psi_term
-- name    : Formalism.L2.Th1.H.CharacterSumTripleLemmas.psi_term
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:45:09.544317+00:00
-- url     : https://prove2.me/theorems/90bc2fdb-61bd-596f-9ad1-74d01dc80af6
-- title:
--   Character Sum Triple Lemmas: psi term
-- statement:
--   The Character Sum Triple Lemmas construction uses the psi term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/DifferentialRepresentation.lean#L137-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/DifferentialRepresentation.lean#L137-L148

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.CharacterSumTripleLemmas
open Formalism.L2.Th1.H.Inv
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.Th1.H.CharacterSumTripleLemmas.psi_term {H : Sesq V} (hH : IsHerm H) {α : V → ℂ} {Λ : AddSubgroup V} (hα : IsSemiChar H Λ α)
    {F : V → ℂ} (hF : F ∈ fixedBy H α Λ) {z y : V} (hzy : z + y ∈ Λ) (v : V) :
    α z * α y * opU H z (opU H y F) v = psiT H α z y * F v := by sorry
