-- Prove2me | Theorems.hex_6a.hex_77.Thm_P2M_GlobalTheory_Ord2_mat_mul__21672798f1b1
-- name    : P2M_GlobalTheory_Ord2_mat_mul__21672798f1b1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:07:20.953089+00:00
-- url     : https://prove2.me/theorems/6a77ada8-279e-5f9b-b57b-6cb9c63dd192
-- title:
--   P2 M Global Theory Ord2 mat mul  21672798f1b1: P2 M Global Theory Ord2 mat mul  21672798f1b1
-- statement:
--   The P2 M Global Theory Ord2 mat mul  21672798f1b1 construction uses the P2 M Global Theory Ord2 mat mul  21672798f1b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalConditionsIndependentOfPlaceOver.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalConditionsIndependentOfPlaceOver.lean#L17-L18

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalConditionsIndependentOfPlaceOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open Pointwise
open GlobalTheory GlobalTheory.Ord2
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_Ord2_mat_mul__21672798f1b1 (W : R2 Ω l) (g h : G ℚ Ω) : mat W (g * h) = mat W g * mat W h := by sorry

alias «GlobalTheory».«Ord2».«mat_mul'» := P2M_GlobalTheory_Ord2_mat_mul__21672798f1b1
