-- Prove2me | Theorems.hex_c0.hex_c2.Thm_GlobalTheory_DefLift_ColHigh_colLie_mem
-- name    : GlobalTheory.DefLift.ColHigh.colLie_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:35:30.055543+00:00
-- url     : https://prove2.me/theorems/c0c2ec18-542e-5f6d-b01c-cf6012c8cdf0
-- title:
--   Col High: col Lie mem
-- statement:
--   The Col High construction uses the col Lie mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColumnHighestWeightPolynomialMap.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColumnHighestWeightPolynomialMap.lean#L88-L91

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

theorem GlobalTheory.DefLift.ColHigh.colLie_mem (d : ℕ) (t : ι) (k l : Fin n) (P : Pol ι m n)
    (hP : P ∈ restrictTotalDegree _ ℂ d) : colLie m t k l P ∈ restrictTotalDegree _ ℂ d := by sorry
