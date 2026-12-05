-- Prove2me | Theorems.hex_59.hex_80.Thm_WeilConjectures_CurveTrace_Nonreduced_quot_alg
-- name    : WeilConjectures.CurveTrace.Nonreduced.quot_alg
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:06.209499+00:00
-- url     : https://prove2.me/theorems/59801774-935f-5310-9bf4-dd8b98cb5cc0
-- title:
--   Localization of $B\otimes_RR/I$ at a prime over the maximal ideal of a local $B$
-- statement:
--   Let $R$ be a ring, $B$ a local $R$-algebra, $I\subset R$ an ideal and $\mathfrak q$ a prime of $B\otimes_R R/I$ whose preimage in $B$ is the maximal ideal. Then $(B\otimes_RR/I)_{\mathfrak q}\cong B/IB$, sending $s\otimes1$ to the class of $s$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 10.12.9 (tag 00DD), p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
universe u

theorem WeilConjectures.CurveTrace.Nonreduced.quot_alg {R : Type u} [CommRing R] {B : Type u} [CommRing B] [IsLocalRing B] [Algebra R B]
    (I : Ideal R) (𝔮 : Ideal (B ⊗[R] (R ⧸ I))) [𝔮.IsPrime]
    (hc : 𝔮.comap (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B) (B := R ⧸ I)).toRingHom =
      IsLocalRing.maximalIdeal B) :
    ∃ e : Localization.AtPrime 𝔮 ≃+* (B ⧸ I.map (algebraMap R B)),
      ∀ s : B, e (algebraMap (B ⊗[R] (R ⧸ I)) (Localization.AtPrime 𝔮) (s ⊗ₜ[R] 1)) =
        Ideal.Quotient.mk _ s := by sorry
