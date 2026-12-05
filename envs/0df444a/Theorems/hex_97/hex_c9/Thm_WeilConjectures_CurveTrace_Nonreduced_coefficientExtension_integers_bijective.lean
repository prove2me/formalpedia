-- Prove2me | Theorems.hex_97.hex_c9.Thm_WeilConjectures_CurveTrace_Nonreduced_coefficientExtension_integers_bijective
-- name    : WeilConjectures.CurveTrace.Nonreduced.coefficientExtension_integers_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:45.752763+00:00
-- url     : https://prove2.me/theorems/97c99ec9-575c-592b-9a99-cdd6d9450330
-- title:
--   The coefficient extension is bijective for the coefficient group $\mathbb Z$
-- statement:
--   For an open immersion $j:X\to P$ and $n\in\mathbb N$, the coefficient extension $\mathbb Z\otimes H^2(P,j_!\mu_n)\to H^2(P,j_!(\mathbb Z\otimes\mu_n))$ (`coefficientExtension j n (ULift ℤ)`) is bijective.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.4, p. 306. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open scoped TensorProduct

theorem WeilConjectures.CurveTrace.Nonreduced.coefficientExtension_integers_bijective {X P : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (n : ℕ) :
    Function.Bijective (coefficientExtension j n (ULift.{1} ℤ)) := by sorry
