-- Prove2me | Theorems.hex_ab.hex_04.Thm_WeilConjectures_Etale_exists_openPoint_isIso_of_smoothOfRelativeDimension_zero
-- name    : WeilConjectures.Etale.exists_openPoint_isIso_of_smoothOfRelativeDimension_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:20.689595+00:00
-- url     : https://prove2.me/theorems/ab04c932-2de0-5275-84f4-29eff4a8874f
-- title:
--   A scheme smooth of relative dimension zero over an algebraically closed field is locally isomorphic to the base
-- statement:
--   Let $K$ be algebraically closed and $f:X\to\operatorname{Spec}K$ smooth of relative dimension $0$. Every point $x\in X$ lies in the image of an open immersion $\iota:W\to X$ such that $f\circ\iota:W\to\operatorname{Spec}K$ is an isomorphism.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.37.7 (tag 02GL), p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.exists_openPoint_isIso_of_smoothOfRelativeDimension_zero {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 0 f] (x : X) :
    ∃ (W : Scheme.{0}) (ι : W ⟶ X) (_ : IsOpenImmersion ι), x ∈ Set.range ι.base ∧ IsIso (ι ≫ f) := by sorry
