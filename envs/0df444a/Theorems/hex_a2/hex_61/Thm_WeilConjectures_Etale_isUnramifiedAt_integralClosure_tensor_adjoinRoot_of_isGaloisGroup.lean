-- Prove2me | Theorems.hex_a2.hex_61.Thm_WeilConjectures_Etale_isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isGaloisGroup
-- name    : WeilConjectures.Etale.isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isGaloisGroup
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:13.757556+00:00
-- url     : https://prove2.me/theorems/a2610aaf-7392-5251-8421-76a52e47ce82
-- title:
--   Unramifiedness after adjoining an n-th root of the uniformizer (local Galois case)
-- statement:
--   Let $A$ be a discrete valuation ring with uniformizer $\pi$, $K=\operatorname{Frac}A$, $L/K$ Galois with group of order $n$ invertible in $A$, and $O_1=A[y]/(y^n-\pi)$. The integral closure of $O_1$ in $O_1\otimes_AL$ is unramified over $O_1$ at every prime containing the image of $\pi$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.2 (special case of Abhyankar's lemma) and its proof, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_19.hex_d4.Def_WeilConjectures_Etale_IsUnramifiedAtIntegralClosureTensorAdjoinRootDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct IsLocalRing

theorem WeilConjectures.Etale.isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isGaloisGroup
    {A K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L]
    (π : A) (hπ : Irreducible π) (n : ℕ) (hG : Nat.card G = n) (hn : IsUnit (n : A))
    (Q : Ideal (integralClosure (AdjoinRoot (X ^ n - C π)) (AdjoinRoot (X ^ n - C π) ⊗[A] L)))
    [Q.IsPrime]
    (hQ : integralClosureTensorMap A (integralClosure A L) L (AdjoinRoot (X ^ n - C π))
      (algebraMap A _ π) ∈ Q) :
    Algebra.IsUnramifiedAt (AdjoinRoot (X ^ n - C π)) Q := by sorry
