-- Prove2me | Theorems.hex_60.hex_17.Thm_GlobalTheory_T_det_twistedSylvester_sq_mul_det_pow_eq_resultant_sq
-- name    : GlobalTheory.T.det_twistedSylvester_sq_mul_det_pow_eq_resultant_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:03:42.233745+00:00
-- url     : https://prove2.me/theorems/6017e035-86ad-5dfe-983f-5d93e6aee909
-- title:
--   T: det twisted Sylvester sq mul det pow eq resultant sq
-- statement:
--   The T construction uses the det twisted Sylvester sq mul det pow eq resultant sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistedSylvesterSqMulDetPowEqResultantSqStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistedSylvesterSqMulDetPowEqResultantSqStatement.lean#L9-L10

import Mathlib
import Definitions.hex_af.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistedSylvesterSqMulDetPowEqResultantSq
import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_98.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistedSylvesterSqMulDetPowEqResultantSqStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.det_twistedSylvester_sq_mul_det_pow_eq_resultant_sq : ∀ (k : Type) [Field k] (a b : ℕ) (A : GL (Fin a) k) (B : Matrix (Fin b) (Fin b) k), LinearMap.det (GlobalTheory.LeviDesc.adL A B) ^ 2 * A.val.det ^ (2 * b) = resultant A.val.charpoly B.charpoly ^ 2 := by sorry
