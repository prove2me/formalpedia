-- Prove2me | Theorems.hex_68.hex_f0.Thm_WeilConjectures_Etale_exists_stage_res1_eq_zero
-- name    : WeilConjectures.Etale.exists_stage_res1_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:01.937004+00:00
-- url     : https://prove2.me/theorems/68f0c437-bc9b-540f-bb5c-6971fc7da238
-- title:
--   $H^1$ classes on $\operatorname{Spec}(C\otimes_FL)$ die in a finite extension
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. Let $A'$ be a noetherian integrally closed strictly henselian local domain with fraction field $F$, $K_s/F$ separable with $K_s$ separably closed, $C$ an $F$-algebra isomorphic to $F\otimes_{A'}A'\{t\}$, and $M$ a finite abelian group of order invertible in $A'$. For every finite subextension $L$ of $K_s/F$ and every $\xi\in H^1(\operatorname{Spec}(C\otimes_FL),M)$ there is a finite subextension $L'\supseteq L$ such that $\xi$ restricts to $0$ on $\operatorname{Spec}(C\otimes_FL')$.
--
--   Here $H^1(X,M)=\operatorname{Ext}^1(\mathbb Z_X,M_X)$ on the small étale site (Lean `H1`), and `res1` is the restriction map along a morphism.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Proposition 2.3 and its proof (2.3.3–2.3.4), pp. 60–62 (PDF pp. 65–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_b7.Def_WeilConjectures_Etale_SepLimit_IsLimitEtaleConeDefs
import Definitions.hex_81.hex_84.Def_WeilConjectures_P1Proper_Torsor0A5G
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.SepLimit

theorem WeilConjectures.Etale.exists_stage_res1_eq_zero (A' : Type) [CommRing A'] [IsDomain A'] [IsNoetherianRing A']
    [IsIntegrallyClosed A'] [HenselianLocalRing A'] [IsSepClosed (ResidueField A')]
    (F : Type) [Field F] [Algebra A' F] [IsFractionRing A' F]
    (Ks : Type) [Field Ks] [Algebra F Ks] [Algebra.IsSeparable F Ks] [IsSepClosed Ks]
    (C : Type) [CommRing C] [Algebra F C] (M : Ab.{1}) [Finite M]
    (hM : IsUnit ((Nat.card M : ℕ) : A')) :
    letI : Algebra A' (THens A' (maximalIdeal A')) := (tBase A' (maximalIdeal A')).toAlgebra
    ∀ (_ : C ≃ₐ[F] F ⊗[A'] THens A' (maximalIdeal A')) (j : (FinSub F Ks)ᵒᵖ)
      (ξ : H1 ((etaleSystem F Ks C).obj j).left M),
      ∃ (j' : (FinSub F Ks)ᵒᵖ) (a : j' ⟶ j),
        res1 ((etaleSystem F Ks C).map a).left M ξ = 0 := by sorry
