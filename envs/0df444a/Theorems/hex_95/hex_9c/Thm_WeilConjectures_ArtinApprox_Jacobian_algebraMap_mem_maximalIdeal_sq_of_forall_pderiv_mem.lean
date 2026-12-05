-- Prove2me | Theorems.hex_95.hex_9c.Thm_WeilConjectures_ArtinApprox_Jacobian_algebraMap_mem_maximalIdeal_sq_of_forall_pderiv_mem
-- name    : WeilConjectures.ArtinApprox.Jacobian.algebraMap_mem_maximalIdeal_sq_of_forall_pderiv_mem
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:32:46.901119+00:00
-- url     : https://prove2.me/theorems/959c555e-02b7-4b62-8133-0b8198dc394a
-- title:
--   A polynomial vanishing with all partial derivatives at a point with separable residue field lies in the square of the maximal ideal
-- statement:
--   Let $K$ be a field, $\sigma$ a finite set, $A$ a local $K[X_v]_{v\in\sigma}$-algebra whose residue field is formally smooth over $K$, and $g\in K[X_v]$. If the image of $g$ and the images of all partial derivatives $\partial g/\partial X_v$ lie in the maximal ideal $\mathfrak m_A$, then the image of $g$ lies in $\mathfrak m_A^2$.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open IsLocalRing MvPolynomial
universe u v
variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

theorem WeilConjectures.ArtinApprox.Jacobian.algebraMap_mem_maximalIdeal_sq_of_forall_pderiv_mem
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra K A] [Algebra (MvPolynomial σ K) A]
    [IsScalarTower K (MvPolynomial σ K) A] [Algebra.FormallySmooth K (ResidueField A)]
    {g : MvPolynomial σ K} (hg : algebraMap _ A g ∈ maximalIdeal A)
    (hd : ∀ v, algebraMap _ A (pderiv v g) ∈ maximalIdeal A) :
    algebraMap _ A g ∈ maximalIdeal A ^ 2 := by sorry
