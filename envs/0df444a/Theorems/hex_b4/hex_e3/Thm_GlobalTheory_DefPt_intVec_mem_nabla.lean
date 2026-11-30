-- Prove2me | Theorems.hex_b4.hex_e3.Thm_GlobalTheory_DefPt_intVec_mem_nabla
-- name    : GlobalTheory.DefPt.intVec_mem_nabla
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:29:42.629712+00:00
-- url     : https://prove2.me/theorems/b4e3151c-47f3-5d7d-86a9-06ed68416185
-- title:
--   Def Pt: int Vec mem nabla
-- statement:
--   The Def Pt construction uses the int Vec mem nabla property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalAtMulTriangularIntVec.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalAtMulTriangularIntVec.lean#L10-L13

import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_46.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalAtMulTriangularIntVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.DefPt

theorem GlobalTheory.DefPt.intVec_mem_nabla {n : ℕ} (la : Fin n → ℕ) (i : Idx la) : intVec la i ∈ nabla la ℤ := by sorry
