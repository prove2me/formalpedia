-- Prove2me | Theorems.hex_62.hex_48.Thm_QEC_Locality_bkSeparatorRecurrence_le_bkScaleRecurrence_card
-- name    : QEC.Locality.bkSeparatorRecurrence_le_bkScaleRecurrence_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T13:34:06.986976+00:00
-- url     : https://prove2.me/theorems/62486ec0-1f8c-4501-9325-d5d7e943c922
-- title:
--   Locality: bk Separator Recurrence le bk Scale Recurrence card
-- statement:
--   The charge of every concrete chosen separator tree is bounded by `S_d` at its size.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Locality/ConnectivityTradeoff/RecursiveSeparator.lean#L467-L511
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Locality/ConnectivityTradeoff/RecursiveSeparator.lean#L467-L511

import Definitions.hex_d3.hex_a0.Def_QEC_Locality_SeparatorProfile_Core
import Definitions.hex_55.hex_e7.Def_QEC_Locality_CorrectableRegions_SemanticDistanceErasure
import Definitions.hex_b9.hex_d8.Def_QEC_Locality_CorrectableRegions_CorrectableRegionClosure
import Definitions.hex_ab.hex_05.Def_QEC_Locality_ConnectivityTradeoff_RecursiveSeparator
set_option autoImplicit false
noncomputable section
open QEC QEC.Locality
open QEC Semantics Coding
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem QEC.Locality.bkSeparatorRecurrence_le_bkScaleRecurrence_card
    (G : ConnectivityGraph ι) (d : Nat) (vertices : Finset ι) :
    bkSeparatorRecurrence G d vertices ≤ bkScaleRecurrence G d vertices.card := by sorry
