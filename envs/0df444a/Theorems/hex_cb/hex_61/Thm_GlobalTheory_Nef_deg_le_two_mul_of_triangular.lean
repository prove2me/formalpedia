-- Prove2me | Theorems.hex_cb.hex_61.Thm_GlobalTheory_Nef_deg_le_two_mul_of_triangular
-- name    : GlobalTheory.Nef.deg_le_two_mul_of_triangular
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:58:00.667079+00:00
-- url     : https://prove2.me/theorems/cb612c54-d51b-4501-8c2f-7812a4e028bf
-- title:
--   Nef: deg le two mul of triangular
-- statement:
--   The Nef construction uses the deg le two mul of triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixDegreeLeTwoMulOfUpperTriangular.lean#L21-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixDegreeLeTwoMulOfUpperTriangular.lean#L21-L116

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_a8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAtOfNe
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldOneVariableTranscendentalFiniteAndEStatement
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_40.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceRestrictionExistsPowStatement
import Definitions.hex_2c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleAdelicMatrixFamilyPullbackExtensionStatement
import Definitions.hex_8d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfLargeAdelicDegreeStatement
import Definitions.hex_a6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BinaryFormSplitsStatement
import Definitions.hex_4c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleDegreeSymmetricPowerFamily
import Definitions.hex_8a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleDegreeTwistFamilyAtPlaceByScalar
import Definitions.hex_28.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeGeOfTwistedSectionStatement
import Definitions.hex_f5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussLemmaSymPowMatrixUpperTriangularPlaceOrderStatement
import Definitions.hex_b5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeEqSumOfScalarSplitStatement
import Definitions.hex_c8.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixDegreeLeTwoMulOfUpperTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef Polynomial

theorem GlobalTheory.Nef.deg_le_two_mul_of_triangular : ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F], IsFF k F →
  ∀ (g : Place k F → Matrix (Fin 2) (Fin 2) F), admitted g → (∀ v, g v 1 0 = 0) → ∀ b : ℝ, LinesLE g b → (deg g : ℝ) ≤ 2 * b := by sorry
