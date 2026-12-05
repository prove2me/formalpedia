-- Prove2me | Theorems.hex_82.hex_39.Thm_WeilConjectures_TraceFormula_Finiteness_exists_descent
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_descent
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:56.022165+00:00
-- url     : https://prove2.me/theorems/8239d5f7-a43c-5e0e-bad5-b81b2547d18c
-- title:
--   Galois-invariant sections descend
-- statement:
--   Let $K\subset A\subset B$ be finite separable extensions with $B/A$ Galois, and $H$ a sheaf on the small étale site of $\operatorname{Spec}K$. Every section $a$ of $H$ over $\operatorname{Spec}B$ fixed by $\mathrm{Gal}(B/A)$ is the restriction of a section over $\operatorname{Spec}A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_84.hex_2f.Def_WeilConjectures_Etale_GaloisNerve

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] (A B : Type) [Field A] [Field B] [Algebra K A] [Algebra K B]
  [Algebra A B] [IsScalarTower K A B] [FiniteDimensional K A] [FiniteDimensional K B]
  [Algebra.IsSeparable K A] [Algebra.IsSeparable K B]
variable [FiniteDimensional A B] [IsGalois A B]

theorem WeilConjectures.TraceFormula.Finiteness.exists_descent (H : SmallEtaleAbelianSheaf (SpecK K))
    (a : ToType (H.obj.obj (op (etaleObj K B))))
    (ha : ∀ τ : Gal(B/A), H.obj.map (autHom K A B τ).op a = a) :
    ∃ b : ToType (H.obj.obj (op (etaleObj K A))), H.obj.map (etaleHom K A B).op b = a := by sorry
