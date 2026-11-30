-- Prove2me | Theorems.hex_b6.hex_55.Thm_QEC_Coding_ExpanderCodes_PK20_ClassicalRowReduction_reducedBoundary_surjective
-- name    : QEC.Coding.ExpanderCodes.PK20.ClassicalRowReduction.reducedBoundary_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:40:14.753864+00:00
-- url     : https://prove2.me/theorems/b65582d8-51f8-4c59-8ee2-2e30144ba2fc
-- title:
--   Classical Row Reduction: reduced Boundary surjective
-- statement:
--   Independent rows give a full-row-rank, hence surjective, check map.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/ClassicalRowReduction.lean#L89-L106
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/ClassicalRowReduction.lean#L89-L106

import Definitions.hex_96.hex_df.Def_QEC_Coding_CodeReduction_DistanceBalancing_Core
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_c7.hex_b1.Def_QEC_Coding_ExpanderCodes_ClassicalRowReduction
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ExpanderCodes QEC.Coding.ExpanderCodes.PK20 QEC.Coding.ExpanderCodes.PK20.ClassicalRowReduction
open QEC.Coding
open QEC.Coding.DistanceBalancing
universe u
variable {bit check : Type u}
variable [Fintype bit] [DecidableEq bit]
variable [Fintype check] [DecidableEq check]

theorem QEC.Coding.ExpanderCodes.PK20.ClassicalRowReduction.reducedBoundary_surjective
    (Y : Word (ZMod 2) bit →ₗ[ZMod 2] Word (ZMod 2) check) :
    Function.Surjective (reducedBoundary Y) := by sorry
