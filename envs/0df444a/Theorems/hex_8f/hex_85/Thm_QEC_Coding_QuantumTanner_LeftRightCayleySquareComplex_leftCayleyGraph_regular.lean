-- Prove2me | Theorems.hex_8f.hex_85.Thm_QEC_Coding_QuantumTanner_LeftRightCayleySquareComplex_leftCayleyGraph_regular
-- name    : QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex.leftCayleyGraph_regular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T00:54:33.294422+00:00
-- url     : https://prove2.me/theorems/8f856bc5-39a6-4342-bacf-270c4beb5859
-- title:
--   Left Right Cayley Square Complex: left Cayley Graph regular
-- statement:
--   The Left Right Cayley Square Complex construction uses the left Cayley Graph regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuantumTanner/CayleySquareGraph.lean#L106-L110
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuantumTanner/CayleySquareGraph.lean#L106-L110

import Definitions.hex_b6.hex_70.Def_QEC_Coding_QuantumTanner_SquareGraph
import Definitions.hex_1f.hex_a2.Def_QEC_Coding_QuantumTanner_CayleyLink
import Definitions.hex_06.hex_07.Def_QEC_Coding_QuantumTanner_HeavyEdges
import Definitions.hex_2c.hex_f3.Def_QEC_Coding_ExpanderCodes_SmallSetExpansionOperators
import Definitions.hex_86.hex_8c.Def_QEC_Coding_QuantumTanner_CayleySquareGraph
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.QuantumTanner QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex
open Classical QEC.Coding.SmallSetExpansion
universe v
variable {G A B Square : Type v} [Group G] [Fintype G] [Fintype A] [Fintype B]
  [Fintype Square]

theorem QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex.leftCayleyGraph_regular (X : LeftRightCayleySquareComplex G A B Square) :
    IsRegular X.leftCayleyGraph (Fintype.card A) := by sorry
