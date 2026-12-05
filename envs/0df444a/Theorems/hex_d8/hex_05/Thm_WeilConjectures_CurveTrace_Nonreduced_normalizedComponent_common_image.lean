-- Prove2me | Theorems.hex_d8.hex_05.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponent_common_image
-- name    : WeilConjectures.CurveTrace.Nonreduced.normalizedComponent_common_image
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:45.790701+00:00
-- url     : https://prove2.me/theorems/d805af83-2c5d-5932-948a-abf86d2787aa
-- title:
--   Two normalizations of a component map to a common closed curve in the reduction
-- statement:
--   Let $k$ be algebraically closed, $j:X\to P$, $p:P\to\operatorname{Spec}k$, $D,E$ two choices of normalized components and $i$ an irreducible component of $X$. There are a closed immersion $v:C\to P_{\mathrm{red}}$ with $C$ separated over $k$ and maps $a:D_i\to C$, $b:E_i\to C$ with $va=D.\mathrm{map}_i$ and $vb=E.\mathrm{map}_i$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.42.11 (tag 09MQ), p. 97, and Lemma 29.55.5 (tag 035Q), p. 143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.normalizedComponent_common_image
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)}
    (D E : NormalizedComponents j p) (i : irreducibleComponents X) :
    ∃ (C : Scheme.{0}) (v : C ⟶ reduction P) (_ : IsClosedImmersion v)
      (a : D.curve i ⟶ C) (b : E.curve i ⟶ C),
      a ≫ v = D.map i ∧ b ≫ v = E.map i ∧ IsSeparated (v ≫ reductionInclusion P ≫ p) := by sorry
