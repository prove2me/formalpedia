-- Prove2me | Theorems.hex_5a.hex_a9.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_local_elemFib_prime
-- name    : WeilConjectures.PoincareDuality.FundSucc.exists_local_elemFib_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:23.397103+00:00
-- url     : https://prove2.me/theorems/5aa9018d-eb85-5b12-b6b5-857fc04d6413
-- title:
--   Elementary fibrations locally on a smooth scheme
-- statement:
--   Let $V$ be reduced and smooth of relative dimension $d+1$ over a field $K$ and $v\in V$. There are an affine open $W\ni v$, a $K$-algebra $B$ of finite type smooth of dimension $d$, an elementary fibration over $B$ containing $W$ as an open, and an étale map $W\to\mathbb A^1_B$, compatibly.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, proof of Lemma 1.14, p. 149 (PDF p. 165): locally, every morphism of type S of relative dimension > 1 factors as X → S → Spec k with d(X/S) = 1. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem WeilConjectures.PoincareDuality.FundSucc.exists_local_elemFib_prime {K : Type} [Field K] {V : Scheme.{0}} [IsReduced V]
    (f : V ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension (d + 1) f] (v : V) :
    ∃ (W : Scheme.{0}) (h : W ⟶ V) (_ : IsOpenImmersion h) (B : Type) (_ : CommRing B)
      (_ : Algebra K B) (_ : Algebra.FiniteType K B) (D : ElemFibData B) (e : W ⟶ D.X)
      (u : W ⟶ Spec (.of (Polynomial B))) (q : Spec (.of B) ⟶ Spec (.of K)),
      IsOpenImmersion e ∧ Etale u ∧ IsAffine W ∧ v ∈ Set.range h ∧
        SmoothOfRelativeDimension d q ∧
        e ≫ D.f = u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)) ∧
        e ≫ D.f ≫ q = h ≫ f ∧ e ≫ D.π = u ≫ P1.ιU B := by sorry
