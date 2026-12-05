-- Prove2me | Theorems.hex_bb.hex_59.Thm_GlobalTheory_T_frobFixedLatticeCondition_smul_of_frobenius_fixed
-- name    : GlobalTheory.T.frobFixedLatticeCondition_smul_of_frobenius_fixed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:29:51.685167+00:00
-- url     : https://prove2.me/theorems/bb597d84-207e-5485-90f1-28caaa8c496a
-- title:
--   T: frob Fixed Lattice Condition smul of frobenius fixed
-- statement:
--   The T construction uses the frob Fixed Lattice Condition smul of frobenius fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobFixedLatticeConditionSmulOfFrobeniusFixedStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobFixedLatticeConditionSmulOfFrobeniusFixedStatement.lean#L10-L11

import Mathlib
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobFixedLatticeConditionSmulOfFrobeniusFixed
import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_78.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobFixedLatticeConditionSmulOfFrobeniusFixedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobFixedLatticeCondition_smul_of_frobenius_fixed : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (r : ℕ) (n : Type) [Fintype n] [DecidableEq n] (U : Fin r → GL n P.R.BdR) (x y : Fin r × n) (a : n → P.R.B) (e : ↥(MaximalUnramifiedExtension l)), fr l r e = e → LatC P U x y a → LatC P U x y (e • a) := by sorry
