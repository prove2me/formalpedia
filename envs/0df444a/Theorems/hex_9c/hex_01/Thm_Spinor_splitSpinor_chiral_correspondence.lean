-- Prove2me | Theorems.hex_9c.hex_01.Thm_Spinor_splitSpinor_chiral_correspondence
-- name    : Spinor.splitSpinor_chiral_correspondence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:24.842+00:00
-- url     : https://prove2.me/theorems/9c017682-2bb3-52db-b959-7d51c7ad5178
-- title:
--   Spinor: split Spinor chiral correspondence
-- statement:
--   Packaged bridge theorem closing ROADMAP §3.2 line 107: in split rank, the canonical chosen
--   even/odd summands `⋀^even W` / `⋀^odd W` coincide with the ambient chiral submodules `S⁺` / `S⁻`
--   of the zero-form regular spinor module `ExteriorAlgebra K Q.wittSubspace = splitSpinorModule Q`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2694-L2704
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2694-L2704

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.splitSpinor_chiral_correspondence (Q : QuadraticForm K V) :
    positiveHalfSpinorModule (K := K) Q =
        positiveChiral (R := K) (M := Q.wittSubspace) (0 : QuadraticForm K Q.wittSubspace) ∧
      negativeHalfSpinorModule (K := K) Q =
        negativeChiral (R := K) (M := Q.wittSubspace) (0 : QuadraticForm K Q.wittSubspace) ∧
      positiveHalfSpinorModule (K := K) Q = evenWittExterior (K := K) Q ∧
      negativeHalfSpinorModule (K := K) Q = oddWittExterior (K := K) Q := by sorry
