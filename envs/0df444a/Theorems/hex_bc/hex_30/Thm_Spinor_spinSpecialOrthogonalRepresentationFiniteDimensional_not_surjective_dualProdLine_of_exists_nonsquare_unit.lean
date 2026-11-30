-- Prove2me | Theorems.hex_bc.hex_30.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_not_surjective_dualProdLine_of_exists_nonsquare_unit
-- name    : Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_not_surjective_dualProdLine_of_exists_nonsquare_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:39.187139+00:00
-- url     : https://prove2.me/theorems/bc30120a-3e52-5cd3-9bf1-47342eb8a709
-- title:
--   Spinor: spin Special Orthogonal Representation Finite Dimensional not surjective dual Prod Line of exists nonsquare unit
-- statement:
--   Consequently, over any field with a nonsquare unit, the ambient split-line spin map is not
--   surjective onto `SO(1,1)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OddClassification.lean#L1040-L1048
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OddClassification.lean#L1040-L1048

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
import Mathlib.LinearAlgebra.Matrix.Unique
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
set_option autoImplicit false
open Spinor
universe uK uM
variable {K : Type uK} [Field K]
variable {M : Type uM} [AddCommGroup M] [Module K M]
open CliffordAlgebra
variable [Invertible (2 : K)]

theorem Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_not_surjective_dualProdLine_of_exists_nonsquare_unit
    (hnsq : ∃ u : Kˣ, u ∉ MonoidHom.range (powMonoidHom (α := Kˣ) 2)) :
    ¬ Function.Surjective (spinSpecialOrthogonalRepresentationFiniteDimensional
      (Q := QuadraticForm.dualProd K K)) := by sorry
