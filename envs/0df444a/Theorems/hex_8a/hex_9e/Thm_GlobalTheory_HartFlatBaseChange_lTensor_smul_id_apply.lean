-- Prove2me | Theorems.hex_8a.hex_9e.Thm_GlobalTheory_HartFlatBaseChange_lTensor_smul_id_apply
-- name    : GlobalTheory.HartFlatBaseChange.lTensor_smul_id_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:55.98313+00:00
-- url     : https://prove2.me/theorems/8a9e328d-a922-5d18-a78f-988ba4c7f65b
-- title:
--   Hart Flat Base Change: l Tensor smul id apply
-- statement:
--   The Hart Flat Base Change construction uses the l Tensor smul id apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HartTensorOfFlat.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HartTensorOfFlat.lean#L20-L26

import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_a4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HartTensorOfFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.HartFlatBaseChange

theorem GlobalTheory.HartFlatBaseChange.lTensor_smul_id_apply (R M O : Type) [CommRing R] [AddCommGroup M] [Module R M] [CommRing O]
    [Algebra R O] (r : R) (x : O ⊗[R] M) :
    (r • LinearMap.id : M →ₗ[R] M).lTensor O x = algebraMap R O r • x := by sorry
