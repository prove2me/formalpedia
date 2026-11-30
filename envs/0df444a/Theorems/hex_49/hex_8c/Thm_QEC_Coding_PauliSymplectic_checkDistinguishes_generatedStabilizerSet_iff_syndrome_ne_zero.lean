-- Prove2me | Theorems.hex_49.hex_8c.Thm_QEC_Coding_PauliSymplectic_checkDistinguishes_generatedStabilizerSet_iff_syndrome_ne_zero
-- name    : QEC.Coding.PauliSymplectic.checkDistinguishes_generatedStabilizerSet_iff_syndrome_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:23:01.885088+00:00
-- url     : https://prove2.me/theorems/498cf3bb-3224-4d9c-ac92-f41ab5a81f26
-- title:
--   Pauli Symplectic: check Distinguishes generated Stabilizer Set iff syndrome ne zero
-- statement:
--   Full generated-stabilizer separation is equivalent to a nonzero syndrome.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L1763-L1768
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L1763-L1768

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

theorem QEC.Coding.PauliSymplectic.checkDistinguishes_generatedStabilizerSet_iff_syndrome_ne_zero
    {κ : Type w} [Fintype κ] (generators : κ → Binary ι) (E : Binary ι) :
    checkDistinguishes (generatedStabilizerSet generators) E ↔
      stabilizerSyndrome generators E ≠ 0 := by sorry
