-- Prove2me | Theorems.hex_99.hex_6b.Thm_numericalRange_sub_smul_one
-- name    : numericalRange_sub_smul_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:15:15.044853+00:00
-- url     : https://prove2.me/theorems/996beb39-a951-5e94-9f20-7b74f0657e77
-- title:
--   numerical Range sub smul one: numerical Range sub smul one
-- statement:
--   Subtracting a scalar operator translates the numerical range.
--
--   Source: https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/NumericalRange/Affine.lean#L42-L46
-- source:
--   https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/NumericalRange/Affine.lean#L42-L46

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Definitions.hex_15.hex_f7.Def_Operator_NumericalRange_Helpers
import Definitions.hex_48.hex_58.Def_Operator_NumericalRange_Affine
set_option autoImplicit false
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem numericalRange_sub_smul_one (A : E →L[ℂ] E) (c : ℂ) :
    numericalRange (A - c • 1) =
      (fun z => z - c) '' numericalRange A := by sorry
