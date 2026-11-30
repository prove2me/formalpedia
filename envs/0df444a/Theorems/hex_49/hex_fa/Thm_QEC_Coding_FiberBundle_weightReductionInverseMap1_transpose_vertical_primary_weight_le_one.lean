-- Prove2me | Theorems.hex_49.hex_fa.Thm_QEC_Coding_FiberBundle_weightReductionInverseMap1_transpose_vertical_primary_weight_le_one
-- name    : QEC.Coding.FiberBundle.weightReductionInverseMap1_transpose_vertical_primary_weight_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T09:16:55.325407+00:00
-- url     : https://prove2.me/theorems/49facb56-ea20-4283-9bfe-372c94191e53
-- title:
--   Fiber Bundle: weight Reduction Inverse Map1 transpose vertical primary weight le one
-- statement:
--   The Fiber Bundle construction uses the weight Reduction Inverse Map1 transpose vertical primary weight le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/WeightReductionDistance.lean#L493-L540
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/WeightReductionDistance.lean#L493-L540

import Definitions.hex_60.hex_fd.Def_QEC_Coding_FiberBundle_WeightReduction
import Definitions.hex_6e.hex_07.Def_QEC_Coding_ChainComplex_HomotopyDistance
import Definitions.hex_9e.hex_dd.Def_QEC_Coding_FiberBundle_ExplicitFamily_HomologyDimension
import Definitions.hex_8c.hex_e4.Def_QEC_Coding_FiberBundle_WeightReductionDistance
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
open scoped BigOperators
universe u
variable {baseZero baseOne fiberZero fiberOne : Type u}
variable [Fintype baseZero] [DecidableEq baseZero]
variable [Fintype baseOne] [DecidableEq baseOne]
variable [Fintype fiberZero] [DecidableEq fiberZero]
variable [Fintype fiberOne] [DecidableEq fiberOne]
variable (D : Data baseZero baseOne fiberZero fiberOne)
local notation "R" => baseSupportRelation D

theorem QEC.Coding.FiberBundle.weightReductionInverseMap1_transpose_vertical_primary_weight_le_one
    (h : ClassicalWeightReduction.HasNoIsolatedVertices R)
    (e : ClassicalWeightReduction.Incidence R) (k : fiberOne) :
    HammingWeight
        (wordLinearMapTranspose (weightReductionInverseMap1 D h)
          (reducedQubitBasisWord D (Sum.inr (Sum.inl e, k)))) ≤ 1 := by sorry
