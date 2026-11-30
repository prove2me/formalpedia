-- Prove2me | Theorems.hex_7d.hex_96.Thm_P2M_Spinor_Cl03QuaternionProd___comm_e1e2_279a213dd9f1
-- name    : P2M_Spinor_Cl03QuaternionProd___comm_e1e2_279a213dd9f1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:01:09.935196+00:00
-- url     : https://prove2.me/theorems/7d96dce9-74a2-552a-9f57-37f84874b289
-- title:
--   P2 M Spinor Cl03 Quaternion Prod   comm e1e2 279a213dd9f1: P2 M Spinor Cl03 Quaternion Prod   comm e1e2 279a213dd9f1
-- statement:
--   `ω` commutes with `e₁ e₂`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Cl03QuaternionProd.lean#L322-L323
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Cl03QuaternionProd.lean#L322-L323

import Definitions.hex_80.hex_38.Def_Spinor_LowDimensional
import Mathlib.Algebra.QuaternionBasis
import Definitions.hex_e6.hex_8e.Def_Spinor_Cl03QuaternionProd
set_option autoImplicit false
open Spinor
open Spinor.Cl03QuaternionProd
noncomputable section
open scoped Quaternion
open CliffordAlgebra
local notation "H" => ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]

theorem P2M_Spinor_Cl03QuaternionProd___comm_e1e2_279a213dd9f1 : ω * (e1 * e2) = (e1 * e2) * ω := by sorry

alias «Spinor».«Cl03QuaternionProd».«ω_comm_e1e2» := P2M_Spinor_Cl03QuaternionProd___comm_e1e2_279a213dd9f1
