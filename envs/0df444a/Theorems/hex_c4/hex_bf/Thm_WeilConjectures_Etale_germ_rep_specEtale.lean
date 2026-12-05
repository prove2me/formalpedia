-- Prove2me | Theorems.hex_c4.hex_bf.Thm_WeilConjectures_Etale_germ_rep_specEtale
-- name    : WeilConjectures.Etale.germ_rep_specEtale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:51.436641+00:00
-- url     : https://prove2.me/theorems/c4bf02c3-61dd-520f-b629-05ebf5bc0a8b
-- title:
--   Germs of higher direct images over an affine base come from an étale algebra
-- statement:
--   Let $K$ be a field, $A$ a finitely generated $K$-algebra, $f:P\to\operatorname{Spec}A$, $q\in\mathbb N$, $G$ an abelian sheaf on $P$, $\rho:A\to\Omega$ with $\Omega$ separably closed, and $y$ in the stalk of $R^qf_*G$ at $\operatorname{Spec}\Omega$. There are a finitely generated $K$-algebra $C$, a $K$-algebra map $\varphi:A\to C$ with $\operatorname{Spec}\varphi$ étale, $\rho':C\to\Omega$ with $\rho'\varphi=\rho$, and a class $x\in H^q(P\times_A\operatorname{Spec}C,G)$ whose germ at $\operatorname{Spec}\Omega$ is $y$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8): $R^pf_*F$ is the sheaf associated to $V\mapsto H^p(X\times_YV,F)$, p. 76. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS), the strict henselization as a colimit over étale neighbourhoods, p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

theorem WeilConjectures.Etale.germ_rep_specEtale {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {P : Scheme.{0}} (f : P ⟶ Spec (.of A)) (q : ℕ) (G : SmallEtaleAbelianSheaf P)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (ρ : A →+* Ω)
    (y : ToType ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.obj
      ((higherDirectImage f q).obj G))) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra K C) (_ : Algebra.FiniteType K C) (φ : A →+* C)
      (_ : φ.comp (algebraMap K A) = algebraMap K C) (_ : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom φ)))
      (ρ' : C →+* Ω) (_ : ρ'.comp φ = ρ)
      (hρ : (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ) =
        𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))
      (x : ToType ((relHPre f q G).obj (op (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))))),
      eqToHom (congrArg (fun m : Spec (.of Ω) ⟶ Spec (.of A) =>
          (Scheme.pointSmallEtale m).sheafFiber.obj ((higherDirectImage f q).obj G)) hρ)
        ((Scheme.pointSmallEtale ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
            Spec.map (CommRingCat.ofHom φ))).toPresheafFiber
          (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))
          (Over.homMk (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) rfl)
          ((higherDirectImage f q).obj G).obj ((toHigherDirectImage f q G).app _ x)) = y := by sorry
