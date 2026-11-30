-- Prove2me | Theorems.hex_6d.hex_3f.Thm_QEC_Coding_PauliSymplectic_syndromeSeparatedByCheckSet_of_scopedByWeight_pair
-- name    : QEC.Coding.PauliSymplectic.syndromeSeparatedByCheckSet_of_scopedByWeight_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:23:08.206701+00:00
-- url     : https://prove2.me/theorems/6d3ff7f4-abe6-411b-8a0d-e7259e5507a7
-- title:
--   Pauli Symplectic: syndrome Separated By Check Set of scoped By Weight pair
-- statement:
--   Two scoped low-weight binary Pauli representatives are separated by a CSS check
--   when their relative representative `E† * F` has a nontrivial X or Z component.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L1886-L1914
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L1886-L1914

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open Classical
open scoped BigOperators
universe u w
open QEC.Coding.PauliSymplectic
variable {ι : Type u} [Fintype ι]
variable [DecidableEq ι]

theorem QEC.Coding.PauliSymplectic.syndromeSeparatedByCheckSet_of_scopedByWeight_pair
    (xCode zCode : LinearCode (ZMod 2) ι) {dX dZ t : Nat}
    (hminX : MinimumDistance zCode.dual dX)
    (hminZ : MinimumDistance xCode.dual dZ)
    (hbound : 2 * t < min dX dZ)
    {E F : Binary ι}
    (hE : E ∈ scopedByWeight (ι := ι) t)
    (hF : F ∈ scopedByWeight (ι := ι) t)
    (hnontrivial :
      (binaryMul (binaryDagger E) F).vector.xPart ≠ 0 ∨
      (binaryMul (binaryDagger E) F).vector.zPart ≠ 0) :
    syndromeSeparatedByCheckSet (binaryCSSCheckSet xCode zCode) E F := by sorry
