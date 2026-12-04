-- Prove2me | Theorems.hex_88.hex_71.Thm_GlobalTheory_DefLift_ColHigh_comm
-- name    : GlobalTheory.DefLift.ColHigh.comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:17.399574+00:00
-- url     : https://prove2.me/theorems/8871b9f2-6b4b-5ecf-b2b2-83e4155e1ba1
-- title:
--   Col High: comm
-- statement:
--   The Col High construction uses the comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColumnHighestWeightPolynomialMap.lean#L36-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColumnHighestWeightPolynomialMap.lean#L36-L60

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

theorem GlobalTheory.DefLift.ColHigh.comm [DecidableEq ι] (t t' : ι) (i k l : Fin n) (P : Pol ι m n) :
    colLie m t i i (colLie m t' k l P) - colLie m t' k l (colLie m t i i P) =
      (if t = t' then ((if i = k then 1 else 0) - (if i = l then 1 else 0) : ℂ) else 0) •
        colLie m t' k l P := by sorry
