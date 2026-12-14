-- Prove2me | Theorems.hex_ab.hex_b1.Thm_FourCubes_formula_of_zero_D
-- name    : FourCubes.formula_of_zero_D
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:48:52.507842+00:00
-- url     : https://prove2.me/theorems/abb15b01-f171-5b0b-9916-e8e30c4c9804
-- title:
--   Vanishing of the four-cube map when D vanishes
-- statement:
--   For the eleven-parameter integer map formula, if the product D of the parameter norms vanishes, the output quadruple is (0,0,0,0).
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/Forward.lean#L363-L391

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward

set_option autoImplicit false

/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]





































end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}















end Quadruple



section Formula

variable {R : Type*} [CommRing R]




























































/-- Each zero norm makes the entire polynomial formula vanish. -/
theorem formula_of_zero_D (p : Parameters ℤ) (hD : p.D = 0) :
    formula p = ⟨0,0,0,0⟩ := by sorry

end Formula








































end FourCubes
