-- Prove2me | Theorems.hex_cd.hex_a6.Thm_P2M_Spinor_Cl03QuaternionProd_pMinus_mul___66dc0486bdaf
-- name    : P2M_Spinor_Cl03QuaternionProd_pMinus_mul___66dc0486bdaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:01:09.990546+00:00
-- url     : https://prove2.me/theorems/cda683f3-f67a-5b65-8700-ed97f431b7ef
-- title:
--   P2 M Spinor Cl03 Quaternion Prod p Minus mul   66dc0486bdaf: P2 M Spinor Cl03 Quaternion Prod p Minus mul   66dc0486bdaf
-- statement:
--   `p₋ * ω = -p₋`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Cl03QuaternionProd.lean#L263-L266
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Cl03QuaternionProd.lean#L263-L266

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

theorem P2M_Spinor_Cl03QuaternionProd_pMinus_mul___66dc0486bdaf : pMinus * ω = -pMinus := by sorry

alias «Spinor».«Cl03QuaternionProd».«pMinus_mul_ω» := P2M_Spinor_Cl03QuaternionProd_pMinus_mul___66dc0486bdaf
