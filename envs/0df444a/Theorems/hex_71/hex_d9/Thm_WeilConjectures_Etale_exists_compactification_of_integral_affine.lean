-- Prove2me | Theorems.hex_71.hex_d9.Thm_WeilConjectures_Etale_exists_compactification_of_integral_affine
-- name    : WeilConjectures.Etale.exists_compactification_of_integral_affine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:44.179437+00:00
-- url     : https://prove2.me/theorems/71d98fa4-93a6-5058-aec7-23b8edda789b
-- title:
--   Smooth compactification of an integral affine curve étale over a smooth curve
-- statement:
--   Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $g:\bar X\to\operatorname{Spec}K$ proper and $i:Z\to\bar X$ a closed immersion whose open complement $X=\bar X\setminus Z$ (with inclusion $\bar\jmath$) is smooth of relative dimension $1$ over $K$. Let $V$ be integral and affine with an étale $j:V\to X$. There are an integral curve $C$ proper and smooth of relative dimension $1$ over $K$, a closed immersion $D\to C$ with $D$ finite over $K$, an isomorphism of $V$ onto $C\setminus D$, and a finite morphism $C\to\bar X$ extending $V\to X\subset\bar X$.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Remark 43.9 (tag 0H1F), p. 93. Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 57.1 (tag 03GT), p. 150. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale

theorem WeilConjectures.Etale.exists_compactification_of_integral_affine
    {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) [IsProper g]
    (i : Zc ⟶ Xb) [IsClosedImmersion i] [SmoothOfRelativeDimension 1 (jCompl i ≫ g)]
    {V : Scheme.{0}} [IsIntegral V] [IsAffine V] (j : V ⟶ (openCompl i).toScheme)
    [AlgebraicGeometry.Etale j] :
    ∃ (C : Scheme.{0}) (d : C ⟶ Spec (.of K)) (_ : IsIntegral C) (_ : IsProper d)
      (_ : SmoothOfRelativeDimension 1 d) (D : Scheme.{0}) (iD : D ⟶ C) (_ : IsClosedImmersion iD)
      (_ : IsFinite (iD ≫ d)) (e : V ⟶ (openCompl iD).toScheme) (_ : IsIso e) (f : C ⟶ Xb)
      (_ : IsFinite f), e ≫ jCompl iD ≫ f = j ≫ jCompl i := by sorry
