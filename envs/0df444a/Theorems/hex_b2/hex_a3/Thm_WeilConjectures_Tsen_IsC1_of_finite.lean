-- Prove2me | Theorems.hex_b2.hex_a3.Thm_WeilConjectures_Tsen_IsC1_of_finite
-- name    : WeilConjectures.Tsen.IsC1.of_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:44:07.369009+00:00
-- url     : https://prove2.me/theorems/b2a37524-4332-53f1-8d9e-5b65fe142771
-- title:
--   A finite extension of a C1 field is C1
-- statement:
--   Let $L/K$ be a finite field extension. If $K$ is quasi-algebraically closed ($C_1$: every homogeneous polynomial of degree $d$ in $n>d>0$ variables has a nontrivial zero), then so is $L$.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Proposition 13.6, proof of (b), first sentence (finite extensions of quasi-algebraically closed fields), with a reference to Shatz, p. 87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_c6.Def_WeilConjectures_Tsen_C1

open WeilConjectures
open WeilConjectures.Tsen
open MvPolynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
local notation "e" => Module.finrank K L

theorem WeilConjectures.Tsen.IsC1.of_finite (hK : IsC1 K) : IsC1 L := by sorry
