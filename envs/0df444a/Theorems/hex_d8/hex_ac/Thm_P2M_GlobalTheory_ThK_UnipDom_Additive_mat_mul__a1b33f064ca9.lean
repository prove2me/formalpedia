-- Prove2me | Theorems.hex_d8.hex_ac.Thm_P2M_GlobalTheory_ThK_UnipDom_Additive_mat_mul__a1b33f064ca9
-- name    : P2M_GlobalTheory_ThK_UnipDom_Additive_mat_mul__a1b33f064ca9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:10:10.799734+00:00
-- url     : https://prove2.me/theorems/d8ac07e0-cc2f-5805-b8da-b60833c1cc28
-- title:
--   P2 M Global Theory Th K Unip Dom Additive mat mul  a1b33f064ca9: P2 M Global Theory Th K Unip Dom Additive mat mul  a1b33f064ca9
-- statement:
--   The P2 M Global Theory Th K Unip Dom Additive mat mul  a1b33f064ca9 construction uses the P2 M Global Theory Th K Unip Dom Additive mat mul  a1b33f064ca9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinateAdditive.lean#L43-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinateAdditive.lean#L43-L43

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.Additive
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ThK_UnipDom_Additive_mat_mul__a1b33f064ca9 {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (u v : UA σ J) : mat (u * v) = mat u * mat v := by sorry

alias «GlobalTheory».«ThK».«UnipDom».«Additive».«mat_mul'» := P2M_GlobalTheory_ThK_UnipDom_Additive_mat_mul__a1b33f064ca9
