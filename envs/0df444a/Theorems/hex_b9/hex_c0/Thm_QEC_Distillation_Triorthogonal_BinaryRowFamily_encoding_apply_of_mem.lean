-- Prove2me | Theorems.hex_b9.hex_c0.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_encoding_apply_of_mem
-- name    : QEC.Distillation.Triorthogonal.BinaryRowFamily.encoding_apply_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T12:07:36.32219+00:00
-- url     : https://prove2.me/theorems/b9c0f73f-9995-4c7b-b4be-e46c12b275b8
-- title:
--   Binary Row Family: encoding apply of mem
-- statement:
--   Exact computational-basis amplitudes of the normalized CSS encoding on `G⊥⊥`.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/CSS.lean#L863-L877
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/CSS.lean#L863-L877

import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Definitions.hex_1d.hex_ba.Def_QEC_Distillation_Universality_OneQubitPhase
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_55.hex_67.Def_QEC_Distillation_Triorthogonal_CSS
import Theorems.hex_d0.hex_82.Thm_QEC_Distillation_EncodedCode_ImplementsLogicalGate_symm

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.Triorthogonal
open Coding Semantics
open Coding.PauliSymplectic
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe uR uM uI
universe u v w
variable {OddRow : Type u} {EvenRow : Type v} {Col : Type w}
variable [Fintype OddRow] [Fintype EvenRow] [Fintype Col]
variable [DecidableEq OddRow] [DecidableEq EvenRow] [DecidableEq Col]
open QEC.Distillation.Triorthogonal.BinaryRowFamily

theorem QEC.Distillation.Triorthogonal.BinaryRowFamily.encoding_apply_of_mem
    (R : BinaryRowFamily OddRow EvenRow Col) (hR : R.IsTriorthogonal)
    (psi : Qubit.QubitRegister OddRow) {bits : Qubit.Bitstring Col}
    (hbits : bitstringWordEquiv Col bits ∈ R.rowCode.dual.dual.carrier) :
    (R.encoding hR psi : Qubit.QubitRegister Col) bits =
      R.cssNormalizationScalar *
        psi ((R.logicalBasisEquivLogicalQuotient hR).symm
          (Submodule.Quotient.mk
            ⟨bitstringWordEquiv Col bits, hbits⟩)) := by sorry
