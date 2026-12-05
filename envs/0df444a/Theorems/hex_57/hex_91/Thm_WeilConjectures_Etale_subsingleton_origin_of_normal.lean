-- Prove2me | Theorems.hex_57.hex_91.Thm_WeilConjectures_Etale_subsingleton_origin_of_normal
-- name    : WeilConjectures.Etale.subsingleton_origin_of_normal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:27.364146+00:00
-- url     : https://prove2.me/theorems/5791282c-41ba-5155-9faa-a663cde27df4
-- title:
--   Reduction to the normal case for the henselized affine line
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$. Let $A_1$ be a noetherian strictly henselian local ring, $K_1$ separably closed with an algebraic map $t_1:A_1\to K_1$, $n$ invertible in $A_1$, every finite $A_1$-algebra which is a domain having finite normalization, and assume `NormalHHyp n Λ v`. Then $H^v\big(\operatorname{Spec}(A_1\{t\}\otimes_{A_1}K_1),\Lambda\big)$ has at most one element, where $A_1\{t\}$ is the henselization of $A_1[t]$ along $(\mathfrak m,t)$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 (reductions to $A$ normal; $A\{t\}\otimes_AA'=A'\{t\}$; the $t$-adic completion of $A'\{t\}$ is $A'[[t]]$), p. 77 (PDF p. 93). Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.7 (tag 0DYE), p. 37. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_be.hex_f7.Def_WeilConjectures_Etale_SubsingletonOriginOfNormalDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.subsingleton_origin_of_normal (n : ℕ) (Λ : Ab.{1}) (v : ℕ) (A₁ : Type) [CommRing A₁]
    [HenselianLocalRing A₁] [IsSepClosed (ResidueField A₁)] [IsNoetherianRing A₁] (K₁ : Type)
    [Field K₁] [IsSepClosed K₁] (t₁ : A₁ →+* K₁) (halg : IsAlgOver t₁) (hnA : IsUnit (n : A₁))
    (hNag : ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra A₁ D] [Module.Finite A₁ D],
      FiniteNormalization D)
    (hN : NormalHHyp n Λ v) :
    letI := (tBase A₁ (maximalIdeal A₁)).toAlgebra; letI := t₁.toAlgebra
    Subsingleton (SmallEtaleCohomology (Spec (.of (THens A₁ (maximalIdeal A₁) ⊗[A₁] K₁)))
      (const (Spec (.of (THens A₁ (maximalIdeal A₁) ⊗[A₁] K₁))) Λ) v) := by sorry
