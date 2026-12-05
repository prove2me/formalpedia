-- Prove2me | Theorems.hex_d6.hex_59.Thm_WeilConjectures_Etale_exists_abhyankar_data_of_isGaloisGroup
-- name    : WeilConjectures.Etale.exists_abhyankar_data_of_isGaloisGroup
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:01.141157+00:00
-- url     : https://prove2.me/theorems/d6598519-bf8e-5c10-b821-7b2ba52b8218
-- title:
--   Local data for Abhyankar's lemma in a Galois extension
-- statement:
--   Let $A$ be a discrete valuation ring with uniformizer $\pi$, $K=\operatorname{Frac}A$, $L/K$ Galois with group $G$ of order $n$ invertible in $A$, and $\mathfrak m$ a maximal ideal of the integral closure of $A$ in $L$, $B$ the localization at $\mathfrak m$. Then $B$ is a noetherian discrete valuation ring, essentially of finite type over $A$, $A\to B$ is local with separable residue field extension, and there are a uniformizer $\pi_B$, $e,d>0$ with $n=ed$, $e$ invertible in $B$, and a unit $w$ with $\pi=w\pi_B^e$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 112.10 (tag 0BRK) and Remark 113.6 (tag 09E8), p. 332–334. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Remark 116.1 (tag 09EM) and Lemma 116.4 (tag 0BRM), p. 342–344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open IsLocalRing

theorem WeilConjectures.Etale.exists_abhyankar_data_of_isGaloisGroup
    {A K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L]
    (π : A) (hπ : Irreducible π) (n : ℕ) (hG : Nat.card G = n) (hn : IsUnit (n : A))
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    IsDiscreteValuationRing (Localization.AtPrime m) ∧ IsNoetherianRing (Localization.AtPrime m) ∧
      Algebra.EssFiniteType A (Localization.AtPrime m) ∧
      IsLocalHom (algebraMap A (Localization.AtPrime m)) ∧
      (∀ [IsLocalHom (algebraMap A (Localization.AtPrime m))],
        letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A)
          (maximalIdeal (Localization.AtPrime m))
        Algebra.IsSeparable (maximalIdeal A).ResidueField
          (maximalIdeal (Localization.AtPrime m)).ResidueField) ∧
      ∃ (πB : Localization.AtPrime m) (e d : ℕ) (w : (Localization.AtPrime m)ˣ),
        maximalIdeal (Localization.AtPrime m) = Ideal.span {πB} ∧ πB ≠ 0 ∧ 0 < e ∧ 0 < d ∧
        n = e * d ∧ IsUnit (e : Localization.AtPrime m) ∧
        algebraMap A (Localization.AtPrime m) π = w * πB ^ e := by sorry
