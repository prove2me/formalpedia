-- Prove2me | Theorems.hex_63.hex_14.Thm_QEC_Distillation_BK05T_tTwirl_diagonalInput
-- name    : QEC.Distillation.BK05T.tTwirl_diagonalInput
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T14:34:47.977878+00:00
-- url     : https://prove2.me/theorems/6314552c-0c0b-44a9-854f-72c460a61912
-- title:
--   BK05 T: t Twirl diagonal Input
-- statement:
--   The actual CPTP/unitary twirl fixes the BK05 diagonal T0/T1 mixture.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/FiveQubitT/Input.lean#L728-L737
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/FiveQubitT/Input.lean#L728-L737

import Definitions.hex_bd.hex_46.Def_QEC_Distillation_Universality_OneQubitMagic
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_a0.hex_af.Def_QEC_Semantics_Entropy_Convexity
import Definitions.hex_65.hex_e7.Def_QEC_Semantics_Instruments_Core
import Definitions.hex_15.hex_75.Def_QEC_Distillation_FiveQubitT_Input
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK05T
open Semantics Semantics.Qubit
open OneQubitMagic
open scoped BigOperators

theorem QEC.Distillation.BK05T.tTwirl_diagonalInput
    (epsilon : Real) (hzero : 0 ≤ epsilon) (hone : epsilon ≤ 1) :
    tTwirl (tDiagonalInput epsilon hzero hone) = tDiagonalInput epsilon hzero hone := by sorry
