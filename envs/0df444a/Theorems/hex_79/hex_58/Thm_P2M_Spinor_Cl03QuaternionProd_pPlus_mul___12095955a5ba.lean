-- Prove2me | Theorems.hex_79.hex_58.Thm_P2M_Spinor_Cl03QuaternionProd_pPlus_mul___12095955a5ba
-- name    : P2M_Spinor_Cl03QuaternionProd_pPlus_mul___12095955a5ba
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:01:07.403134+00:00
-- url     : https://prove2.me/theorems/79583972-492e-5eb6-9d15-600fb0b60e47
-- title:
--   P2 M Spinor Cl03 Quaternion Prod p Plus mul   12095955a5ba: P2 M Spinor Cl03 Quaternion Prod p Plus mul   12095955a5ba
-- statement:
--   `p₊ * ω = p₊`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Cl03QuaternionProd.lean#L258-L260
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Cl03QuaternionProd.lean#L258-L260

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

theorem P2M_Spinor_Cl03QuaternionProd_pPlus_mul___12095955a5ba : pPlus * ω = pPlus := by sorry

alias «Spinor».«Cl03QuaternionProd».«pPlus_mul_ω» := P2M_Spinor_Cl03QuaternionProd_pPlus_mul___12095955a5ba
