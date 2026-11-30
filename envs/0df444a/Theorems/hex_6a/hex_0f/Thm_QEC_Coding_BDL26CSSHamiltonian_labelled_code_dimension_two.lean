-- Prove2me | Theorems.hex_6a.hex_0f.Thm_QEC_Coding_BDL26CSSHamiltonian_labelled_code_dimension_two
-- name    : QEC.Coding.BDL26CSSHamiltonian.labelled_code_dimension_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T05:31:19.839269+00:00
-- url     : https://prove2.me/theorems/6a0f8a35-8f66-4feb-9d62-cdcff895e302
-- title:
--   BDL26 CSSHamiltonian: labelled code dimension two
-- statement:
--   Binary logical exponent one corresponds to complex codespace dimension two.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/LogicalDimension.lean#L55-L57
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/LogicalDimension.lean#L55-L57

import Definitions.hex_b5.hex_03.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_Gibbs
import Definitions.hex_1b.hex_f2.Def_QEC_Coding_FiniteAlternatingConstruction_FiniteCohomology
import Definitions.hex_42.hex_99.Def_QEC_Coding_Stabilizer_FiniteFieldPauli
import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26CSSHamiltonian
open Classical BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open PauliSymplectic Semantics MultiscaleDecoder
variable (S : OddScale) (n : Nat)

theorem QEC.Coding.BDL26CSSHamiltonian.labelled_code_dimension_two : (labelledCode S n).dimension = 2 := by sorry
