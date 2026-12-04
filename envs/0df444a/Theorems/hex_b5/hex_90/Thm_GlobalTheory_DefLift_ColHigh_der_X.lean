-- Prove2me | Theorems.hex_b5.hex_90.Thm_GlobalTheory_DefLift_ColHigh_der_X
-- name    : GlobalTheory.DefLift.ColHigh.der_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:17.165617+00:00
-- url     : https://prove2.me/theorems/b590e85f-c911-5e85-bb3a-cc7dedf05253
-- title:
--   Col High: der X
-- statement:
--   The Col High construction uses the der X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColumnHighestWeightPolynomialMap.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColumnHighestWeightPolynomialMap.lean#L26-L34

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_4d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegreeStatement
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_4f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnHighestWeightPolynomialMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.DefLift
open GlobalTheory.DefLift.ColHigh
variable {ι : Type} {m n : ℕ}

theorem GlobalTheory.DefLift.ColHigh.der_X [DecidableEq ι] (t t' : ι) (k l j : Fin n) (a : Fin m) :
    der m t k l (X (t', a, j)) = if t' = t ∧ j = l then X (t, a, k) else 0 := by sorry
