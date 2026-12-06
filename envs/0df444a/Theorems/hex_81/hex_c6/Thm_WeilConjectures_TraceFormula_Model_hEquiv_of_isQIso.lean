-- Prove2me | Theorems.hex_81.hex_c6.Thm_WeilConjectures_TraceFormula_Model_hEquiv_of_isQIso
-- name    : WeilConjectures.TraceFormula.Model.hEquiv_of_isQIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T15:42:09.269785+00:00
-- url     : https://prove2.me/theorems/81c6f303-586c-59ad-80e7-141fe15a43b8
-- title:
--   A quasi-isomorphism between bounded complexes of finite free modules is a homotopy equivalence
-- statement:
--   Let $C$, $D$ be complexes of finite free $R$-modules given by matrices, both zero in degrees $>N$, and $f:C\to D$ a morphism of complexes which is a quasi-isomorphism. Then $f$ is a homotopy equivalence: there is a homotopy equivalence $C\to D$ whose direct map is $f$.
-- source:
--   The Stacks Project, Derived Categories, Lemma 13.19.8 (Tag 064B). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_06.hex_63.Def_WeilConjectures_TraceFormula_ModuleComplexesHeavy1
import Definitions.hex_b6.hex_f7.Def_WeilConjectures_TraceFormula_ModuleComplexesHeavy2

set_option autoImplicit false
open WeilConjectures.TraceFormula.Model
open Matrix
open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal
universe u

theorem WeilConjectures.TraceFormula.Model.hEquiv_of_isQIso {R : Type u} [CommRing R] {r r' : ℕ → ℕ} {C : MatCx R r} {D : MatCx R r'} {N : ℕ} (hr : ∀ i, N < i → r i = 0) (hr' : ∀ i, N < i → r' i = 0)
    {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} (hf : IsHom C D f)
    (hq : Cx.IsQIso C.toCx D.toCx (lin f)) : ∃ K : HEquiv C D, K.f = f := by sorry
