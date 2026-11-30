-- Prove2me | Theorems.hex_73.hex_f1.Thm_QEC_Coding_BDL26HistoryLogicalResidual_suffix_left_inverse
-- name    : QEC.Coding.BDL26HistoryLogicalResidual.suffix_left_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T19:02:01.104763+00:00
-- url     : https://prove2.me/theorems/73f13833-9781-4538-932f-1e09f2a76c86
-- title:
--   BDL26 History Logical Residual: suffix left inverse
-- statement:
--   The BDL26 History Logical Residual construction uses the suffix left inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/HistoryLogicalResidual/Intervals.lean#L92-L94
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/HistoryLogicalResidual/Intervals.lean#L92-L94

import Definitions.hex_95.hex_18.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryErrorTelescoping
import Definitions.hex_37.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_LogicalQubitPreservation
import Definitions.hex_7f.hex_7c.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryLogicalResidual_Intervals
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26HistoryLogicalResidual
open MultiscaleDecoder BDL26HistorySyndromeSensitivity BDL26HistoryErrorTelescoping
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge
open scoped Classical
variable (S : OddScale) (n : Nat)

theorem QEC.Coding.BDL26HistoryLogicalResidual.suffix_left_inverse (a b : LevelIndex n) (x : FC.H1 S (a.val+2)) :
    (suffixEquiv S n a b).symm (suffixEquiv S n a b x) = x := by sorry
