-- Prove2me | Theorems.hex_c2.hex_47.Thm_GlobalTheory_FockScalarType_dnOp_mem_charSub
-- name    : GlobalTheory.FockScalarType.dnOp_mem_charSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:36:58.963074+00:00
-- url     : https://prove2.me/theorems/c247ddf0-c073-5354-88ec-5087c22021f3
-- title:
--   Fock Scalar Type: dn Op mem char Sub
-- statement:
--   The Fock Scalar Type construction uses the dn Op mem char Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionHomogeneousEigenvector.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionHomogeneousEigenvector.lean#L97-L100

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActDualPairCommutingLieActions
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HarmonicAllOfCompact
import Definitions.hex_73.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.FockScalarType
variable {p q r s : ℕ}

theorem GlobalTheory.FockScalarType.dnOp_mem_charSub {x : ℚ} {Z : Mat r s} (hZ : IsPC Z) {d : ℕ} {v : Pol p q r s}
    (hv : v ∈ homog (Ln p q r s) d) (hc : v ∈ charSub p q r s x) :
    dnOp (kron2 p q Z) v ∈ charSub p q r s x := by sorry
