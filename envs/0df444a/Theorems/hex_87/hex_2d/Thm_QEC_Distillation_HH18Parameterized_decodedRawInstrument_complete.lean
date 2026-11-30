-- Prove2me | Theorems.hex_87.hex_2d.Thm_QEC_Distillation_HH18Parameterized_decodedRawInstrument_complete
-- name    : QEC.Distillation.HH18Parameterized.decodedRawInstrument_complete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T17:01:03.013646+00:00
-- url     : https://prove2.me/theorems/872d4214-0df1-44da-850d-0e92a3a6fd03
-- title:
--   HH18 Parameterized: decoded Raw Instrument complete
-- statement:
--   Completeness of the literal decoded raw Kraus family.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/DecodedInstrument.lean#L77-L84
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/DecodedInstrument.lean#L77-L84

import Definitions.hex_bc.hex_98.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_PhysicalEndpoint
import Definitions.hex_88.hex_93.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_Decoder
import Definitions.hex_19.hex_3b.Def_QEC_Semantics_Channels_Instrument
import Definitions.hex_dc.hex_e6.Def_QEC_Semantics_Instruments_TensorPower_BornMass
import Definitions.hex_64.hex_26.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_DecodedInstrument
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
attribute [local instance] QEC.Distillation.HH18Parameterized.instDecodedInstrumentClassicalDecidable

theorem QEC.Distillation.HH18Parameterized.decodedRawInstrument_complete {w r m : Nat}
    (h : Admissible w r m) (hdegree : 3 * r < m) :
    (decodedRawInstrument h hdegree).kraus.Complete := by sorry
