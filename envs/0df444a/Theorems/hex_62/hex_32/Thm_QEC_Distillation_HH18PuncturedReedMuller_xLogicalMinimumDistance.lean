-- Prove2me | Theorems.hex_62.hex_32.Thm_QEC_Distillation_HH18PuncturedReedMuller_xLogicalMinimumDistance
-- name    : QEC.Distillation.HH18PuncturedReedMuller.xLogicalMinimumDistance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T15:51:23.255456+00:00
-- url     : https://prove2.me/theorems/62327fea-125e-4101-905a-d2cdd30f7f48
-- title:
--   HH18 Punctured Reed Muller: x Logical Minimum Distance
-- statement:
--   The attained X-logical distance is the punctured Reed--Muller coset
--   distance for the actual HH18 parity-check presentation.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Core/PuncturedReedMuller.lean#L259-L270
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Core/PuncturedReedMuller.lean#L259-L270

import Definitions.hex_81.hex_c3.Def_QEC_Coding_CSS_Distance
import Definitions.hex_d9.hex_a5.Def_QEC_Coding_Stabilizer_JointMeasurement
import Definitions.hex_29.hex_c3.Def_QEC_Coding_ReedMuller_Punctured
import Definitions.hex_1d.hex_ba.Def_QEC_Distillation_Universality_OneQubitPhase
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_55.hex_67.Def_QEC_Distillation_Triorthogonal_CSS
import Definitions.hex_2a.hex_e3.Def_QEC_Distillation_Triorthogonal_Transversal
import Definitions.hex_88.hex_cb.Def_QEC_Distillation_LowOverheadProtocol_Core_PuncturedReedMuller
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18PuncturedReedMuller
open Coding Semantics
open Coding.ReedMuller Coding.PuncturedReedMuller
open Coding.PauliSymplectic
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite

theorem QEC.Distillation.HH18PuncturedReedMuller.xLogicalMinimumDistance {w r m : Nat} (h : Admissible w r m) :
    CSSXLogicalMinimumDistance (zParityCheck w r m) (xParityCheck w r m)
      (binomialTail (m - r) w) := by sorry
