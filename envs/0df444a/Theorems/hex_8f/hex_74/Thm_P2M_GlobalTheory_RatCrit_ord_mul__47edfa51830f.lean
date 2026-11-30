-- Prove2me | Theorems.hex_8f.hex_74.Thm_P2M_GlobalTheory_RatCrit_ord_mul__47edfa51830f
-- name    : P2M_GlobalTheory_RatCrit_ord_mul__47edfa51830f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:14:17.928278+00:00
-- url     : https://prove2.me/theorems/8f7462bd-be8e-599b-94e7-aca97566c232
-- title:
--   P2 M Global Theory Rat Crit ord mul  47edfa51830f: P2 M Global Theory Rat Crit ord mul  47edfa51830f
-- statement:
--   The P2 M Global Theory Rat Crit ord mul  47edfa51830f construction uses the P2 M Global Theory Rat Crit ord mul  47edfa51830f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRationalPowerSeriesOfAdelicIntegralPositiveRad.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRationalPowerSeriesOfAdelicIntegralPositiveRad.lean#L36-L40

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_ce.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRatOfHankelEventuallyZeroStatement
import Definitions.hex_8d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HankelDeterminantIntegralOfQuotientStatement
import Definitions.hex_19.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRationalPowerSeriesOfAdelicIntegralPositiveRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatCrit
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem P2M_GlobalTheory_RatCrit_ord_mul__47edfa51830f (v : Place k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord v (x * y) = ord v x + ord v y := by sorry

alias «GlobalTheory».«RatCrit».«ord_mul'» := P2M_GlobalTheory_RatCrit_ord_mul__47edfa51830f
