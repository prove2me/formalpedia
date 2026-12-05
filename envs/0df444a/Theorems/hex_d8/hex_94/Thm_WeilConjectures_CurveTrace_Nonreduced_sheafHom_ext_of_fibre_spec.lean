-- Prove2me | Theorems.hex_d8.hex_94.Thm_WeilConjectures_CurveTrace_Nonreduced_sheafHom_ext_of_fibre_spec
-- name    : WeilConjectures.CurveTrace.Nonreduced.sheafHom_ext_of_fibre_spec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:57.122478+00:00
-- url     : https://prove2.me/theorems/d89445da-6197-5538-a7cb-3615fe94ca7c
-- title:
--   Over an algebraically closed field, maps of étale sheaves are determined by their stalks
-- statement:
--   Let $K$ be algebraically closed and $f,g:F\to G$ maps of abelian étale sheaves on $\operatorname{Spec}K$. If $f$ and $g$ agree on stalks at the geometric point $\operatorname{Spec}K$, then $f=g$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.29.10 (tag 03PU), p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.sheafHom_ext_of_fibre_spec {K : Type} [Field K] [IsAlgClosed K]
    {F G : SmallEtaleAbelianSheaf (Spec (.of K))} (f g : F ⟶ G)
    (h : (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map f =
      (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map g) : f = g := by sorry
