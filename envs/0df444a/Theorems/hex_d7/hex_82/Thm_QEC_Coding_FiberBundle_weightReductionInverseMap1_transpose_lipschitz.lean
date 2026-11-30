-- Prove2me | Theorems.hex_d7.hex_82.Thm_QEC_Coding_FiberBundle_weightReductionInverseMap1_transpose_lipschitz
-- name    : QEC.Coding.FiberBundle.weightReductionInverseMap1_transpose_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T09:17:02.740144+00:00
-- url     : https://prove2.me/theorems/d78274ec-eb96-4dab-ac6c-b2dfd5d003a1
-- title:
--   Fiber Bundle: weight Reduction Inverse Map1 transpose lipschitz
-- statement:
--   The transpose of the concrete HHO20 bundle inverse loses at most the
--   maximum original check degree in Hamming weight.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/WeightReductionDistance.lean#L598-L618
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/WeightReductionDistance.lean#L598-L618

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

theorem QEC.Coding.FiberBundle.weightReductionInverseMap1_transpose_lipschitz
    (h : ClassicalWeightReduction.HasNoIsolatedVertices R)
    {L : Nat} (hOne : 1 ≤ L)
    (hCheckDegree : ∀ c : baseZero,
      Fintype.card (ClassicalWeightReduction.CheckNeighbor R c) ≤ L)
    (x : Word (ZMod 2)
      (QubitIndex
        (ClassicalWeightReduction.WeightReducedCheck R)
        (ClassicalWeightReduction.WeightReducedBit R)
        fiberZero fiberOne)) :
    HammingWeight
        (wordLinearMapTranspose (weightReductionInverseMap1 D h) x) ≤
      L * HammingWeight x := by sorry
