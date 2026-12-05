-- Prove2me | Theorems.hex_da.hex_39.Thm_AlgebraicGeometry_affine_normalization_units_mod_constants_injective
-- name    : AlgebraicGeometry.affine_normalization_units_mod_constants_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:26.022325+00:00
-- url     : https://prove2.me/theorems/da39c26d-5bc0-587e-95df-cffdbe23bea0
-- title:
--   Reduction to the normalization of a projective closure
-- statement:
--   Let $k$ be algebraically closed and $X$ an integral affine scheme of finite type over $k$. There are $n$, a closed immersion $e:X\to\mathbb A^n_k$ over $k$ and the standard open immersion $\mathbb A^n_k\to\mathbb P^n_k$ such that, writing $Z$ for the scheme-theoretic image of $X$ in $\mathbb P^n_k$ (integral, quasi-separated), $\nu:Z^\nu\to Z$ for its normalization and $X^\nu=X\times_ZZ^\nu$ with projection $p:X^\nu\to X$:
--
--   - $X\to Z$ is an open immersion, $\nu$ is finite and surjective, $Z^\nu$ is integral with integrally closed local rings and proper over $k$, $X^\nu\to Z^\nu$ is an open immersion and $p$ is surjective;
--   - $p$ induces an injective homomorphism $\Gamma(X,\mathcal O)^\times/k^\times\hookrightarrow\Gamma(X^\nu,\mathcal O)^\times/k^\times$, so finite generation for $X^\nu$ implies finite generation for $X$.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.2 (tag 04L5) and its proof, p. 52. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_04.hex_89.Def_AlgebraicGeometry_Scheme_BoundaryUnits_BoundaryUnitsFiniteGeneration
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace

open AlgebraicGeometry
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.BoundaryUnits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.affine_normalization_units_mod_constants_injective
    (k : Type u) [hk : Field k] [hkclosed : IsAlgClosed k]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [hXint : IsIntegral X] [hXaffine : IsAffine X]
    [hf : LocallyOfFiniteType f] :
    ∃ (n : ℕ)
      (chart : 𝔸(ULift.{u} (Fin n); Spec (.of k)) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
      (e : X ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)))
      (hZint : IsIntegral (e ≫ chart).image)
      (hZqs : QuasiSeparatedSpace (e ≫ chart).image),
      letI instZint : IsIntegral (e ≫ chart).image := hZint
      letI instZqs : QuasiSeparatedSpace (e ≫ chart).image := hZqs
      let Z := (e ≫ chart).image
      let η := Z.fromSpecStalk (genericPoint Z)
      let ν := η.fromNormalization
      let j := (e ≫ chart).toImage
      let Xnorm := pullback ν j
      let p : Xnorm ⟶ X := pullback.snd ν j
      IsOpenImmersion chart ∧ IsClosedImmersion e ∧
      e ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) = f ∧
      chart ≫ ProjSpace.π k n = (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) ∧
      IsOpenImmersion j ∧ IsFinite ν ∧ Surjective ν ∧
      IsIntegral η.normalization ∧
      (∀ x : η.normalization, IsIntegrallyClosed (η.normalization.presheaf.stalk x)) ∧
      IsProper (ν ≫ (e ≫ chart).imageι ≫ ProjSpace.π k n) ∧
      IsOpenImmersion (pullback.fst ν j) ∧ Surjective p ∧
      ∃ φ : (Γ(X, ⊤)ˣ ⧸ constantUnits k X f ⊤) →*
          (Γ(Xnorm, ⊤)ˣ ⧸ constantUnits k Xnorm (p ≫ f) ⊤),
        Function.Injective φ ∧
        (∀ a : Γ(X, ⊤)ˣ, φ (QuotientGroup.mk a) =
          QuotientGroup.mk ((Units.map p.appTop.hom.toMonoidHom) a)) ∧
        (Group.FG (Γ(Xnorm, ⊤)ˣ ⧸ constantUnits k Xnorm (p ≫ f) ⊤) →
          Group.FG (Γ(X, ⊤)ˣ ⧸ constantUnits k X f ⊤)) := by sorry
