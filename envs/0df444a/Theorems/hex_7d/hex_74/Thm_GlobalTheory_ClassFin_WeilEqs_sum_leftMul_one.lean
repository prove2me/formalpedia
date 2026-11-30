-- Prove2me | Theorems.hex_7d.hex_74.Thm_GlobalTheory_ClassFin_WeilEqs_sum_leftMul_one
-- name    : GlobalTheory.ClassFin.WeilEqs.sum_leftMul_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:52:09.665736+00:00
-- url     : https://prove2.me/theorems/7d746a4c-e46d-4c04-900b-02d2a470a504
-- title:
--   Weil Eqs: sum left Mul one
-- statement:
--   The Weil Eqs construction uses the sum left Mul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRationalEquationsWeilRestriction.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRationalEquationsWeilRestriction.lean#L46-L49

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_39.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CoordsLeftMulMatrixConstBaseChangeStatement
import Definitions.hex_ec.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalCoordPolynomialBaseChangeStatement
import Definitions.hex_b7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RestrictScalarsMatrixOfBasisHomInjectiveIsUnitStatement
import Definitions.hex_c0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalEquationsWeilRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.WeilEqs
variable {κ β R : Type} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [CommRing R] [Algebra ℚ R]
variable {A : Type} [CommRing A] [Algebra R A]

theorem GlobalTheory.ClassFin.WeilEqs.sum_leftMul_one (b : Module.Basis β R A) (x : A) (k : β) :
    ∑ l, Algebra.leftMulMatrix b x k l * b.repr 1 l = b.repr x k := by sorry
