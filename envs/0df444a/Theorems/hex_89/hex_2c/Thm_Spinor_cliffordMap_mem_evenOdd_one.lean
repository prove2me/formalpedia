-- Prove2me | Theorems.hex_89.hex_2c.Thm_Spinor_cliffordMap_mem_evenOdd_one
-- name    : Spinor.cliffordMap_mem_evenOdd_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:26.157238+00:00
-- url     : https://prove2.me/theorems/892c7797-2c6e-5f1f-97c5-250fdee86f14
-- title:
--   Spinor: clifford Map mem even Odd one
-- statement:
--   An isometric map preserves the odd Clifford grading.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L83-L97
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L83-L97

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
variable {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K V₂}

theorem Spinor.cliffordMap_mem_evenOdd_one
    (e : Q₁.IsometryEquiv Q₂)
    {a : CliffordAlgebra Q₁} (ha : a ∈ CliffordAlgebra.evenOdd Q₁ 1) :
    CliffordAlgebra.map e.toIsometry a ∈ CliffordAlgebra.evenOdd Q₂ 1 := by sorry
