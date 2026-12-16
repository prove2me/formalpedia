-- Prove2me | Theorems.hex_8a.hex_52.Thm_Sublemma_MO_mo_324640_v2
-- name    : Sublemma.MO.mo_324640_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:55.771395+00:00
-- url     : https://prove2.me/theorems/8a522881-0c34-5acf-8fbf-52595a725009
-- title:
--   The Hessian and catalecticant of a binary quartic
-- statement:
--   Let $f=ax^4+bx^3y+cx^2y^2+dxy^3+ey^4$ over a field of characteristic zero. Form the $3\times3$ Hankel matrix with successive antidiagonals $a,b/4,c/6,d/4,e$. Let $M_{ij}$ be its unsigned minor deleting row $i$ and column $j$, indexed from zero. Write $H=(8ac-3b^2)x^4+4(6ad-bc)x^3y+2(24ae+3bd-2c^2)x^2y^2+4(6be-cd)xy^3+(8ce-3d^2)y^4$. Show that $H$ and $(f_{xx}f_{yy}-f_{xy}^2)/3$ both equal $48\sum_{i,j=0}^2 M_{ij}y^{4-i-j}x^{i+j}$.
-- source:
--   https://mathoverflow.net/questions/324640

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Definitions.hex_fe.hex_8c.Def_Sublemma_Defs_mo_324640

set_option autoImplicit false

open Sublemma.Defs.mo_324640
open MvPolynomial

namespace Sublemma.MO
theorem mo_324640_v2 : ∀ (K : Type) [Field K] [CharZero K] (a b c d e x y : K),
    explicitH a b c d e x y = 48 * gM (minorMatrix (cat a b c d e)) x y ∧
    (1 / 3 : K) * eval ![x, y] (hessDet (quartic a b c d e)) =
      48 * gM (minorMatrix (cat a b c d e)) x y := by sorry
end Sublemma.MO
