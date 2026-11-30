-- Prove2me | Theorems.hex_6c.hex_da.Thm_GlobalTheory_T_weightSpace_tensor_ringHom_finrank_pos
-- name    : GlobalTheory.T.weightSpace_tensor_ringHom_finrank_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:39:59.749502+00:00
-- url     : https://prove2.me/theorems/6cda63f9-9f59-4bbc-bf40-7ce3ae1ae1de
-- title:
--   T: weight Space tensor ring Hom finrank pos
-- statement:
--   The T construction uses the weight Space tensor ring Hom finrank pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightSpaceTensorRingHomFinrankPosStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightSpaceTensorRingHomFinrankPosStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSpaceTensorRingHomFinrankPos
import Mathlib
import Definitions.hex_d3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSpaceTensorRingHomFinrankPosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weightSpace_tensor_ringHom_finrank_pos : ∀ (k : Type) [Field k] [IsAlgClosed k] (C : Type) [CommRing C] [Module.Free ℤ C] [Module.Finite ℤ C] (χ : C →+* k), 0 < Module.finrank k ↥(⨅ c : C, (((Algebra.lmul k (k ⊗[ℤ] C)).toRingHom.comp (Algebra.TensorProduct.includeRight : C →ₐ[ℤ] k ⊗[ℤ] C).toRingHom) c).maxGenEigenspace (χ c)) := by sorry
