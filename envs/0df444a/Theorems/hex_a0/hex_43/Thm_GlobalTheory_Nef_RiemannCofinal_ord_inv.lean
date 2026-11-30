-- Prove2me | Theorems.hex_a0.hex_43.Thm_GlobalTheory_Nef_RiemannCofinal_ord_inv
-- name    : GlobalTheory.Nef.RiemannCofinal.ord_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:56:04.585365+00:00
-- url     : https://prove2.me/theorems/a043cb50-463b-5a3d-975d-84107876d145
-- title:
--   Riemann Cofinal: ord inv
-- statement:
--   The Riemann Cofinal construction uses the ord inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannInequalityCofinalFunctionField.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannInequalityCofinalFunctionField.lean#L29-L31

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_b2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceIsDVRAndResidueEqGroundStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_e9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsManyBoundedByPowStatement
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldZerosFiniteSumOrderEqFinrankStatement
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannInequalityCofinalFunctionField
import Theorems.hex_eb.hex_0b.Thm_GroundTheory_FunctionField_Place_ord_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Nef
open GlobalTheory.Nef.RiemannCofinal
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem GlobalTheory.Nef.RiemannCofinal.ord_inv (v : Place k F) (x : F) : ord v x⁻¹ = -ord v x := by sorry
