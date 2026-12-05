-- Prove2me | Theorems.hex_bf.hex_9b.Thm_WeilConjectures_Etale_exists_etNbhd_kills_fibre_cohomology
-- name    : WeilConjectures.Etale.exists_etNbhd_kills_fibre_cohomology
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:04.908684+00:00
-- url     : https://prove2.me/theorems/bf9bfade-4d73-5f59-8994-40da6b0a5a46
-- title:
--   An étale neighbourhood that kills fibre cohomology in positive degrees
-- statement:
--   $H^i(X,\Lambda)$ denotes étale cohomology with coefficients $\Lambda=\mathbb Z/\ell^{\nu+1}$. Let $A$ be a strictly henselian noetherian local ring which is a strict henselization of a scheme locally of finite type over a perfect field, $\ell$ invertible in $A$, $t:\operatorname{Spec}K\to\operatorname{Spec}A$ a geometric point with $K$ algebraic over the image of $A$, $X$ affine with an étale $c:X\to\mathbb A^1_A$, $a$ a geometric point of $X$ whose image in $\mathbb A^1_A$ is closed and lies over the closed point, and $S$ a finite set of positive integers. There is an étale neighbourhood $N\to X$ of $a$ such that, on geometric fibres at $t$, the restriction $H^v(X_t,\Lambda)\to H^v(N_t,\Lambda)$ is zero for $v\in S$, and every element of $H^0(X_t,\Lambda)$ restricts to $N_t$ as the pullback of an element of $H^0(\operatorname{Spec}K,\Lambda)$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 (local acyclicity), pp. 76–79 (PDF pp. 92–95). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.exists_etNbhd_kills_fibre_cohomology
    (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
    (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
    {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
    {X : Scheme.{0}} [IsAffine X] (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ X)
    (ha₁ : IsClosed ({(a ≫ c) default} : Set (Spec (.of (Polynomial A)))))
    (ha₂ : (a ≫ c ≫ piA1 A) default = IsLocalRing.closedPoint A)
    (hK : IsAlgOver (baseK t).hom) (S : Finset ℕ) (hS : ∀ v ∈ S, 0 < v) :
    ∃ N : EtNbhd a,
      (∀ v ∈ S, ∀ x, pullbackH (fibMap t (c ≫ piA1 A) N.u) (Lam.{0} ℓ ν) v x = 0) ∧
      ∀ x, ∃ c₀ : SmallEtaleCohomology (Spec (.of K)) (const _ (Lam.{0} ℓ ν)) 0,
        pullbackH (fibMap t (c ≫ piA1 A) N.u) (Lam.{0} ℓ ν) 0 x =
          pullbackH (pullback.snd (N.u ≫ c ≫ piA1 A) t) (Lam.{0} ℓ ν) 0 c₀ := by sorry
