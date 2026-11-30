-- Prove2me | Theorems.hex_71.hex_02.Thm_GlobalTheory_rTensor_lsmul_apply_eq_smul
-- name    : GlobalTheory.rTensor_lsmul_apply_eq_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:34:57.205094+00:00
-- url     : https://prove2.me/theorems/7102e8df-1660-4662-9100-51c398382c9f
-- title:
--   Global Theory: r Tensor lsmul apply eq smul
-- statement:
--   The Global Theory construction uses the r Tensor lsmul apply eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulRegularTensorOfQuotientFlat.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulRegularTensorOfQuotientFlat.lean#L12-L18

import Mathlib
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulRegularTensorOfQuotientFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory

theorem GlobalTheory.rTensor_lsmul_apply_eq_smul {A X Y : Type} [CommRing A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (f : A) (t : X ⊗[A] Y) :
    (LinearMap.lsmul A X f).rTensor Y t = f • t := by sorry
