-- Prove2me | Theorems.hex_59.hex_ba.Thm_QEC_Coding_FiniteFieldPauli_detectableOn_cssQuditCode_extendLocal_of_card_lt
-- name    : QEC.Coding.FiniteFieldPauli.detectableOn_cssQuditCode_extendLocal_of_card_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T05:50:05.32921+00:00
-- url     : https://prove2.me/theorems/59bac83b-d623-4d8f-a164-f02ff2d3c953
-- title:
--   Finite Field Pauli: detectable On css Qudit Code extend Local of card lt
-- statement:
--   Algebraic CSS distance detects every small-region operator after qudit relabelling.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/FiniteFieldPauli.lean#L1883-L1907
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/FiniteFieldPauli.lean#L1883-L1907

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_0c.hex_6e.Def_QEC_Semantics_ErrorCorrection_Detectability
import Definitions.hex_3b.hex_98.Def_QEC_Semantics_ErrorCorrection_FiniteAlphabetLocality
import Definitions.hex_8f.hex_5b.Def_QEC_Semantics_ErrorCorrection_QuditNoInformation
import Definitions.hex_2c.hex_90.Def_QEC_Coding_QLDPC_BPTMeasurementDistance
import Definitions.hex_e1.hex_7e.Def_QEC_Semantics_ErrorCorrection_QuditMatrixElements
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Definitions.hex_42.hex_99.Def_QEC_Coding_Stabilizer_FiniteFieldPauli
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.FiniteFieldPauli
open Classical
universe u v
variable {F : Type u} {ι : Type v} [Field F] [Fintype F] [Fintype ι]
set_option maxHeartbeats 1000000

theorem QEC.Coding.FiniteFieldPauli.detectableOn_cssQuditCode_extendLocal_of_card_lt
    {ι' : Type u} [Fintype ι']
    (xCode zCode : LinearCode F ι')
    (horth : xCode.carrier ≤ zCode.dual.carrier)
    (d : Nat) (hminimum : AlgebraicCSSMinimumDistance xCode zCode d)
    (S : Semantics.QuditSubsystem (fun _ : ι' => Fintype.card F))
    (hcard : S.selected.card < d)
    (E : Semantics.Operator S.selectedSystem) :
    Semantics.DetectableOn (cssQuditCode xCode zCode)
      (S.extendLocalToRegister E) := by sorry
