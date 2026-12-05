-- Prove2me | Theorems.hex_71.hex_99.Thm_WeilConjectures_Etale_elemFib_geometric_fibre_data
-- name    : WeilConjectures.Etale.elemFib_geometric_fibre_data
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:36:51.68558+00:00
-- url     : https://prove2.me/theorems/71996097-850e-5f17-8127-684d6fc62b68
-- title:
--   The geometric fibre of an elementary fibration
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. Let $a:W\to X$ be an open immersion with $W$ smooth of relative dimension $1$ over $\operatorname{Spec}A$, and $s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ with $\Omega$ a field. Then $X_s=X\times_A\Omega\to\operatorname{Spec}\Omega$ is proper, and there is a closed immersion $i:Z\to X_s$ with $W_s=W\times_XX_s$ isomorphic to the open complement of $i$, compatibly with the maps to $X_s$, this complement being smooth of relative dimension $1$ over $\Omega$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 45.6 (tag 01WL): base change of finite morphisms, p. 107. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.elemFib_geometric_fibre_data {A : Type} [CommRing A] (D : ElemFibData A)
    {W : Scheme.{0}} (a : W ⟶ D.X) [IsOpenImmersion a] [SmoothOfRelativeDimension 1 (a ≫ D.f)]
    {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    IsProper (pullback.snd D.f s) ∧ ∃ (Zc : Scheme.{0}) (i : Zc ⟶ pullback D.f s) (_ : IsClosedImmersion i)
      (e : pullback a (pullback.fst D.f s) ≅ (openCompl i).toScheme),
      e.hom ≫ jCompl i = pullback.snd a (pullback.fst D.f s) ∧
        SmoothOfRelativeDimension 1 (jCompl i ≫ pullback.snd D.f s) := by sorry
