-- Prove2me | Theorems.hex_be.hex_3a.Thm_WeilConjectures_Etale_etale_rationalPoints_cover
-- name    : WeilConjectures.Etale.etale_rationalPoints_cover
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:14.520498+00:00
-- url     : https://prove2.me/theorems/be3a1ec9-64c7-5af6-8f4a-4020f8e6c768
-- title:
--   An étale algebra over an algebraically closed field is covered by finitely many rational points
-- statement:
--   Let $K$ be algebraically closed, $B$ a finitely generated $K$-algebra with $\operatorname{Spec}B\to\operatorname{Spec}K$ étale, and $e\in\mathbb N$. There are finitely many $K$-points $\chi_k:B\to K$ whose sections $\operatorname{Spec}\chi_k$ are open immersions covering $\operatorname{Spec}B$, and likewise their base changes $\mathbb A^e_K\to\mathbb A^e_B$ are open immersions covering $\mathbb A^e_B$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 10.143.4 (tag 00U3), p. 384; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 e), (2.9.2)–(2.9.3) and proof, p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.etale_rationalPoints_cover {K : Type} [Field K] [IsAlgClosed K] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hB : Etale (Spec.map (CommRingCat.ofHom (algebraMap K B)))) (e : ℕ) :
    ∃ (n : ℕ) (χ : Fin n → (B →ₐ[K] K)),
      (∀ k, IsOpenImmersion (Spec.map (CommRingCat.ofHom (χ k).toRingHom))) ∧
      (∀ x : Spec (.of B), ∃ k, x ∈ Set.range (Spec.map (CommRingCat.ofHom (χ k).toRingHom)).base) ∧
      (∀ k, IsOpenImmersion (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)))) ∧
      ∀ y : Spec (.of (MvPolynomial (Fin e) B)), ∃ k,
        y ∈ Set.range (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom))).base := by sorry
