-- Prove2me | Theorems.hex_c5.hex_9a.Thm_Spinor_wittSplitSpinRepresentation_mem_evenWittExterior
-- name    : Spinor.wittSplitSpinRepresentation_mem_evenWittExterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:18:19.374282+00:00
-- url     : https://prove2.me/theorems/c59a9b4b-c40c-5fb6-9f0a-22ff78e714d0
-- title:
--   Spinor: witt Split Spin Representation mem even Witt Exterior
-- statement:
--   The Spinor construction uses the witt Split Spin Representation mem even Witt Exterior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2495-L2499
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2495-L2499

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
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]

theorem Spinor.wittSplitSpinRepresentation_mem_evenWittExterior (Q : QuadraticForm K V)
    {g : spinGroup (QuadraticForm.dualProd K Q.wittSubspace)}
    {x : WittExteriorModel (K := K) Q} (hx : x ∈ evenWittExterior (K := K) Q) :
    wittSplitSpinRepresentation (K := K) Q g x ∈ evenWittExterior (K := K) Q := by sorry
