-- Prove2me | Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
-- name    : Spinor.evenSplitSpin_smul_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:16:44.44351+00:00
-- url     : https://prove2.me/theorems/8852274a-e1c8-54c4-ae73-4b161415bde1
-- title:
--   Spinor: even Split Spin smul def
-- statement:
--   The Spinor construction uses the even Split Spin smul def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2423-L2426
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2423-L2426

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]

theorem Spinor.evenSplitSpin_smul_def (W : Submodule K V)
    (g : spinGroup (QuadraticForm.dualProd K W))
    (x : evenExteriorSubmodule (K := K) W) :
    g • x = evenSplitSpinRepresentation (K := K) W g x := by sorry

attribute [defeq] Spinor.evenSplitSpin_smul_def
