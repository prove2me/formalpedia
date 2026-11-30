-- Prove2me | Theorems.hex_57.hex_e1.Thm_QEC_Semantics_QuantumChannel_toFiniteInstrument_inducedMap_apply
-- name    : QEC.Semantics.QuantumChannel.toFiniteInstrument_inducedMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T11:49:22.22394+00:00
-- url     : https://prove2.me/theorems/57e15141-09ab-46cc-ad09-c9af892455fe
-- title:
--   Quantum Channel: to Finite Instrument induced Map apply
-- statement:
--   Pointwise form of the exact chosen-instrument/channel map equality.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/Channels/Instrument.lean#L81-L84
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/Channels/Instrument.lean#L81-L84

import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_cb.hex_a2.Def_QEC_Semantics_Instruments_Sequential_DependentComposition
import Definitions.hex_19.hex_3b.Def_QEC_Semantics_Channels_Instrument
set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder
noncomputable section
open QEC.Semantics.QuantumChannel
variable {H K : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
variable [NormedAddCommGroup K] [InnerProductSpace Complex K] [FiniteQuantumSystem K]

theorem QEC.Semantics.QuantumChannel.toFiniteInstrument_inducedMap_apply (Φ : QuantumChannel H K)
    (A : Operator H) :
    (Φ.toFiniteInstrument).kraus.inducedMap A = Φ A := by sorry
