-- Prove2me | Theorems.hex_4a.hex_f2.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_correctionExponentInt_cast8
-- name    : QEC.Distillation.Triorthogonal.BinaryRowFamily.correctionExponentInt_cast8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T12:38:16.647713+00:00
-- url     : https://prove2.me/theorems/4af2d3fd-c923-4171-ba41-7e8b50cd75ee
-- title:
--   Binary Row Family: correction Exponent Int cast8
-- statement:
--   The Binary Row Family construction uses the correction Exponent Int cast8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/Transversal.lean#L2332-L2354
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/Transversal.lean#L2332-L2354

import Definitions.hex_55.hex_67.Def_QEC_Distillation_Triorthogonal_CSS
import Definitions.hex_2a.hex_e3.Def_QEC_Distillation_Triorthogonal_Transversal
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.Triorthogonal
open Semantics
open Coding
open Coding.PauliSymplectic
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe u
variable {Index : Type u} [Fintype Index] [DecidableEq Index]
universe uO uE uC
open QEC.Distillation.Triorthogonal.BinaryRowFamily
variable {OddRow : Type uO} {EvenRow : Type uE} {Col : Type uC}
variable [Fintype OddRow] [Fintype EvenRow] [Fintype Col]
variable [DecidableEq OddRow] [DecidableEq EvenRow] [DecidableEq Col]

theorem QEC.Distillation.Triorthogonal.BinaryRowFamily.correctionExponentInt_cast8
    (R : BinaryRowFamily OddRow EvenRow Col)
    (bits : Qubit.Bitstring Col) :
    (R.correctionExponentInt bits : ZMod 8) =
      R.correctionExponent8 (bitstringWordEquiv Col bits) := by sorry
