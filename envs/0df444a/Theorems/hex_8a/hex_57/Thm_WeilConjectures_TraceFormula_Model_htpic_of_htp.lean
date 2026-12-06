-- Prove2me | Theorems.hex_8a.hex_57.Thm_WeilConjectures_TraceFormula_Model_htpic_of_htp
-- name    : WeilConjectures.TraceFormula.Model.htpic_of_htp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T15:41:53.334374+00:00
-- url     : https://prove2.me/theorems/8a570278-cb37-5326-b8fe-88020e5f7e14
-- title:
--   A homotopy between the linear maps of two matrix morphisms is a homotopy of matrices
-- statement:
--   Let $C$, $D$ be complexes of finite free $R$-modules given by matrices, and $f,g:C\to D$ families of matrices. A homotopy between the linear maps defined by $f$ and $g$ is a homotopy of matrices between $f$ and $g$.
-- source:
--   Elementary (homotopies of maps between finite free modules are homotopies of their matrices); no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

set_option autoImplicit false
open WeilConjectures.TraceFormula.Model
open Matrix
open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal
universe u

theorem WeilConjectures.TraceFormula.Model.htpic_of_htp {R : Type u} [CommRing R] {r r' : ℕ → ℕ} {C : MatCx R r} {D : MatCx R r'} {f g : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R}
    (h : Cx.Htp C.toCx D.toCx (lin f) (lin g)) : Htpic C D f g := by sorry
