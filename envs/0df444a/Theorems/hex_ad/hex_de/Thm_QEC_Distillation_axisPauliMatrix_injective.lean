-- Prove2me | Theorems.hex_ad.hex_de.Thm_QEC_Distillation_axisPauliMatrix_injective
-- name    : QEC.Distillation.axisPauliMatrix_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T14:10:13.41958+00:00
-- url     : https://prove2.me/theorems/addec3b9-3bbf-4f04-b836-19ee6024463c
-- title:
--   Distillation: axis Pauli Matrix injective
-- statement:
--   The concrete Pauli-axis matrix determines its transparent Bloch axis.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Universality/SU2AxisCircle.lean#L70-L80
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Universality/SU2AxisCircle.lean#L70-L80

import Definitions.hex_82.hex_07.Def_QEC_Distillation_Universality_OneQubitGeneratedUniversality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Definitions.hex_24.hex_47.Def_QEC_Distillation_Universality_SU2AxisCircle
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open GeneratedUniversality

theorem QEC.Distillation.axisPauliMatrix_injective : Function.Injective axisPauliMatrix := by sorry
