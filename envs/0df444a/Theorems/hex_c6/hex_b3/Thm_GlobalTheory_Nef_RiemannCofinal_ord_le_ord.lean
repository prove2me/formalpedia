-- Prove2me | Theorems.hex_c6.hex_b3.Thm_GlobalTheory_Nef_RiemannCofinal_ord_le_ord
-- name    : GlobalTheory.Nef.RiemannCofinal.ord_le_ord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:56:01.800159+00:00
-- url     : https://prove2.me/theorems/c6b3e96e-970c-5c26-905c-5260eaf9a417
-- title:
--   Riemann Cofinal: ord le ord
-- statement:
--   The Riemann Cofinal construction uses the ord le ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannInequalityCofinalFunctionField.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannInequalityCofinalFunctionField.lean#L40-L44

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_b2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceIsDVRAndResidueEqGroundStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_e9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsManyBoundedByPowStatement
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldZerosFiniteSumOrderEqFinrankStatement
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannInequalityCofinalFunctionField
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

theorem GlobalTheory.Nef.RiemannCofinal.ord_le_ord (v : Place k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : v.1 x ≤ v.1 y) :
    ord v y ≤ ord v x := by sorry
