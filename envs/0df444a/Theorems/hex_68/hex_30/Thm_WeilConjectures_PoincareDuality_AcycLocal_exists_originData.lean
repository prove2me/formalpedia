-- Prove2me | Theorems.hex_68.hex_30.Thm_WeilConjectures_PoincareDuality_AcycLocal_exists_originData
-- name    : WeilConjectures.PoincareDuality.AcycLocal.exists_originData
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:21.804876+00:00
-- url     : https://prove2.me/theorems/6830ac46-1af5-5966-9972-8ca7c847a3a4
-- title:
--   Data for the reduction to the origin
-- statement:
--   There are a noetherian henselian local ring $A_1$ with separably closed residue field in which $\ell$ is invertible, a purely inseparable extension $K_1$ of $K$ separably closed, and $t_1:A_1\to K_1$ with $K_1$ algebraic over $A_1$, such that finite domains over $A_1$ have finite normalization, with the compatibilities used in the reduction of local acyclicity to the origin.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé XV (M. Artin), proof of Théorème 2.1, pp. 127–128 (PDF pp. 134–135): reduction to a rational point of the fibre and to the henselization of an algebra of finite type over ℤ. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization
variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
  (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)
omit [Fact ℓ.Prime]
include hA hℓ ha₁ ha₂ hK

theorem WeilConjectures.PoincareDuality.AcycLocal.exists_originData :
    ∃ (A₁ : Type) (_ : CommRing A₁) (_ : HenselianLocalRing A₁)
      (_ : IsSepClosed (ResidueField A₁)) (_ : IsNoetherianRing A₁) (K₁ : Type) (_ : Field K₁)
      (_ : IsSepClosed K₁) (_ : Algebra K K₁) (_ : IsPurelyInseparable K K₁) (t₁ : A₁ →+* K₁)
      (_ : IsAlgOver t₁) (_ : (ℓ : K₁) ≠ 0) (_ : IsUnit (ℓ : A₁))
      (_ : ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra A₁ D] [Module.Finite A₁ D],
        FiniteNormalization D),
      letI := (tBase A₁ (maximalIdeal A₁)).toAlgebra; letI := t₁.toAlgebra
      letI : Algebra A (OSh a) := (baseOSh a).toAlgebra; letI : Algebra A K := (baseK t).hom.toAlgebra
      letI : Algebra A K₁ := ((algebraMap K K₁).comp (baseK t).hom).toAlgebra
      ∃ (χ : OSh a ⊗[A] K →+* THens A₁ (maximalIdeal A₁) ⊗[A₁] K₁)
        (lam : THens A₁ (maximalIdeal A₁) ⊗[A₁] K₁ →+* OSh a ⊗[A] K₁),
        ∀ x, lam (χ x) = tensorRight (OSh a) (baseK t).hom K₁ x := by sorry
