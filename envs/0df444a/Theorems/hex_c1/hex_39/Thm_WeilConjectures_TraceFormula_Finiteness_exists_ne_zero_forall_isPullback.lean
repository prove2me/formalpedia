-- Prove2me | Theorems.hex_c1.hex_39.Thm_WeilConjectures_TraceFormula_Finiteness_exists_ne_zero_forall_isPullback
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_ne_zero_forall_isPullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:42.171453+00:00
-- url     : https://prove2.me/theorems/c1391303-ee6d-545d-b2c1-a03a6b11e0aa
-- title:
--   A property true near the generic fibre of a universally closed morphism holds after inverting one element
-- statement:
--   Let $P$ be a property of morphisms of schemes, local on the source and stable under base change, $B$ a domain and $h:X\to\operatorname{Spec}B$ universally closed such that every point over the generic point has an open neighbourhood $V$ with $P(V\to\operatorname{Spec}B)$. There is $b\ne0$ such that every base change of $h$ to a $B$-algebra in which $b$ is invertible has $P$.
-- source:
--   Auxiliary lemma of this formalization (algebraic geometry, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

theorem WeilConjectures.TraceFormula.Finiteness.exists_ne_zero_forall_isPullback (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P] [P.IsStableUnderBaseChange]
    {B : Type u} [CommRing B] [IsDomain B] {X : Scheme.{u}} (h : X ⟶ Spec (.of B))
    [UniversallyClosed h]
    (hgen : ∀ x : X, (h.base x).asIdeal = ⊥ → ∃ V : X.Opens, x ∈ V ∧ P (V.ι ≫ h)) :
    ∃ b : B, b ≠ 0 ∧ ∀ (B' : Type u) [CommRing B'] [Algebra B B'],
      IsUnit (algebraMap B B' b) → ∀ {X' : Scheme.{u}} (g : X' ⟶ X) (h' : X' ⟶ Spec (.of B')),
        IsPullback g h' h (Spec.map (CommRingCat.ofHom (algebraMap B B'))) → P h' := by sorry
