-- Prove2me | Theorems.hex_a1.hex_d7.Thm_WeilConjectures_Etale_cycleRange_line_eq_rename
-- name    : WeilConjectures.Etale.cycleRange_line_eq_rename
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:23.200629+00:00
-- url     : https://prove2.me/theorems/a1d75b57-e802-5112-bb08-c622aafac8ed
-- title:
--   Forgetting the $i$-th coordinate of affine space as a cyclic renaming followed by the projection of the last factor
-- statement:
--   For a commutative ring $A$, $n\in\mathbb N$ and $i\in\{0,\dots,n\}$, the composite of $\operatorname{Spec}$ of the renaming of variables by the inverse of the cycle $(0\,1\,\cdots\,i)$ (`Fin.cycleRange i`), the inverse of the identification $\mathbb A^{n+1}_A\cong\mathbb A^1_{A[x_1,\dots,x_n]}$ (`relativePolynomialSuccIso`) and the structure map $\mathbb A^1_{A[x_1..x_n]}\subset\mathbb P^1\to\operatorname{Spec}A[x_1,\dots,x_n]$ equals $\operatorname{Spec}$ of the renaming $\mathrm{Fin.succAbove}\ i$, i.e. the projection forgetting the $i$-th coordinate.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization (renaming of polynomial variables). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK (relativePolynomialSuccIso)

theorem WeilConjectures.Etale.cycleRange_line_eq_rename (A : Type) [CommRing A] (n : ℕ) (i : Fin (n + 1)) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) (Fin.cycleRange i).symm).toRingHom) ≫
        (relativePolynomialSuccIso A n).inv ≫ (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) (Fin.succAbove i)).toRingHom) := by sorry
