-- Prove2me | Theorems.hex_89.hex_fc.Thm_Spinor_even_eq_algebraMap_of_commute
-- name    : Spinor.even_eq_algebraMap_of_commute
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:54.312609+00:00
-- url     : https://prove2.me/theorems/89fcc08b-5e9d-5286-99dd-9c57f71735c7
-- title:
--   Spinor: even eq algebra Map of commute
-- statement:
--   In finite-dimensional nondegenerate rank, an even Clifford element commuting with every
--   Clifford element is scalar.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L43-L151
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L43-L151

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Definitions.hex_a8.hex_85.Def_Spinor_Covering
set_option autoImplicit false
open Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

theorem Spinor.even_eq_algebraMap_of_commute [FiniteDimensional K V] (hQ : Q.Nondegenerate)
    {a : CliffordAlgebra Q} (ha : a ∈ CliffordAlgebra.even Q)
    (hcomm : ∀ b : CliffordAlgebra Q, Commute a b) :
    ∃ r : K, a = algebraMap K (CliffordAlgebra Q) r := by sorry
