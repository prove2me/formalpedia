-- Prove2me | Theorems.hex_c6.hex_6e.Thm_QEC_Coding_PauliSymplectic_syndromeSeparatedByCheckSet_generatedStabilizerSet_iff_relative_syndrome_ne_zero
-- name    : QEC.Coding.PauliSymplectic.syndromeSeparatedByCheckSet_generatedStabilizerSet_iff_relative_syndrome_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:27:37.567049+00:00
-- url     : https://prove2.me/theorems/c66eee19-8c82-44e4-a61f-e92e61ee2c19
-- title:
--   Pauli Symplectic: syndrome Separated By Check Set generated Stabilizer Set iff relative syndrome ne zero
-- statement:
--   The legacy pair-separation predicate over the generated stabilizer is exactly a
--   nonzero generator syndrome for the relative binary Pauli.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L1775-L1780
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L1775-L1780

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
omit [DecidableEq ι]

theorem QEC.Coding.PauliSymplectic.syndromeSeparatedByCheckSet_generatedStabilizerSet_iff_relative_syndrome_ne_zero
    {κ : Type w} [Fintype κ] (generators : κ → Binary ι) (E F : Binary ι) :
    syndromeSeparatedByCheckSet (generatedStabilizerSet generators) E F ↔
      stabilizerSyndrome generators (binaryMul (binaryDagger E) F) ≠ 0 := by sorry
