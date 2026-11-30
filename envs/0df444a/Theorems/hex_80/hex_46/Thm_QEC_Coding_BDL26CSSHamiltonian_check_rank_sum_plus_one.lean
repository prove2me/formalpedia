-- Prove2me | Theorems.hex_80.hex_46.Thm_QEC_Coding_BDL26CSSHamiltonian_check_rank_sum_plus_one
-- name    : QEC.Coding.BDL26CSSHamiltonian.check_rank_sum_plus_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T14:28:21.265311+00:00
-- url     : https://prove2.me/theorems/80469831-265e-4e20-83ce-f4673a9d3259
-- title:
--   BDL26 CSSHamiltonian: check rank sum plus one
-- statement:
--   The BDL26 CSSHamiltonian construction uses the check rank sum plus one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/LogicalDimension.lean#L73-L78
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/LogicalDimension.lean#L73-L78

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

theorem QEC.Coding.BDL26CSSHamiltonian.check_rank_sum_plus_one :
    CSSGibbs.checkRank (zSyndrome S n) + CSSGibbs.checkRank (xSyndrome S n) + 1 =
      Fintype.card (Physical S n) := by sorry
