-- Prove2me | Theorems.hex_9d.hex_60.Thm_QEC_Coding_BDL26FiniteAlternatingCore_replacementKind_eq_rx_iff
-- name    : QEC.Coding.BDL26FiniteAlternatingCore.replacementKind_eq_rx_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T13:22:17.975203+00:00
-- url     : https://prove2.me/theorems/9d6060e0-3eea-4d1d-a6ef-2bf23466e303
-- title:
--   BDL26 Finite Alternating Core: replacement Kind eq rx iff
-- statement:
--   The parity selector names RX exactly at even source levels.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/Core.lean#L314-L316
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/Core.lean#L314-L316

import Definitions.hex_e4.hex_b5.Def_QEC_Coding_FourDimensionalToricCode_Decoder_Multiscale
import Mathlib.LinearAlgebra.StdBasis
import Definitions.hex_b6.hex_7f.Def_QEC_Coding_FiniteAlternatingConstruction_Core
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26FiniteAlternatingCore
open MultiscaleDecoder
open Module
attribute [instance] FiniteCochainCarrier.fintypeC0
attribute [instance] FiniteCochainCarrier.fintypeC1
attribute [instance] FiniteCochainCarrier.fintypeC2

theorem QEC.Coding.BDL26FiniteAlternatingCore.replacementKind_eq_rx_iff (i : Nat) :
    replacementKind i = .rx ↔ i % 2 = 0 := by sorry
