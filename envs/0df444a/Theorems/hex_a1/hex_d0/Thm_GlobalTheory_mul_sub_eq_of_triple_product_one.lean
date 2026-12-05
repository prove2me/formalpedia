-- Prove2me | Theorems.hex_a1.hex_d0.Thm_GlobalTheory_mul_sub_eq_of_triple_product_one
-- name    : GlobalTheory.mul_sub_eq_of_triple_product_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:26.609304+00:00
-- url     : https://prove2.me/theorems/a1d0c3bd-7287-58f1-ae09-9d4b44caf0d8
-- title:
--   Global Theory: mul sub eq of triple product one
-- statement:
--   The Global Theory construction uses the mul sub eq of triple product one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelActsTriviallyOnDiscriminantGroup.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelActsTriviallyOnDiscriminantGroup.lean#L43-L44

import Mathlib
import Definitions.hex_47.hex_9d.Def_Formalism_LocalToGlobal_HermitianForms_DefsGH
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_a5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelActsTriviallyOnDiscriminantGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.UG Formalism.L2.Forms Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.mul_sub_eq_of_triple_product_one {A : Type} [CommRing A] (P Q T d e : A) (h : P * Q * T = 1) (hd : d = 1 + T * e) :
    P * (d * Q - Q) = e := by sorry
