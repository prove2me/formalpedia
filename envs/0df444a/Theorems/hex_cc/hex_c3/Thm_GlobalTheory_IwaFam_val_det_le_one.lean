-- Prove2me | Theorems.hex_cc.hex_c3.Thm_GlobalTheory_IwaFam_val_det_le_one
-- name    : GlobalTheory.IwaFam.val_det_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:10:22.139924+00:00
-- url     : https://prove2.me/theorems/ccc3a279-fe42-51bc-94e1-cf5c1227ef90
-- title:
--   Iwa Fam: val det le one
-- statement:
--   The Iwa Fam construction uses the val det le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionAdmissibleFamily.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionAdmissibleFamily.lean#L23-L27

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_e3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionAdmissibleFamily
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
open GlobalTheory GlobalTheory.IwaFam
open Matrix
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem GlobalTheory.IwaFam.val_det_le_one (v : Place k F) {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (h : ∀ i j, v.1 (M i j) ≤ 1) : v.1 M.det ≤ 1 := by sorry
