-- Prove2me | Theorems.hex_b1.hex_3d.Thm_GlobalTheory_DefLift_ColHigh_diag_monomial
-- name    : GlobalTheory.DefLift.ColHigh.diag_monomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:45:38.60253+00:00
-- url     : https://prove2.me/theorems/b13d1eb2-b716-5a49-bb35-a3467cdc68a0
-- title:
--   Col High: diag monomial
-- statement:
--   The Col High construction uses the diag monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColumnHighestWeightPolynomialMap.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColumnHighestWeightPolynomialMap.lean#L62-L65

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

theorem GlobalTheory.DefLift.ColHigh.diag_monomial (t : ι) (k : Fin n) (s : ι × Fin m × Fin n →₀ ℕ) (c : ℂ) :
    colLie m t k k (monomial s c) = ((∑ a, (s (t, a, k) : ℤ) : ℤ) : ℂ) • monomial s c := by sorry
