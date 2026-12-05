-- Prove2me | Theorems.hex_90.hex_92.Thm_WeilConjectures_PoincareDuality_TraceFK_exists_chartCurve_finiteModelRefinement
-- name    : WeilConjectures.PoincareDuality.TraceFK.exists_chartCurve_finiteModelRefinement
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:09.687405+00:00
-- url     : https://prove2.me/theorems/9092277c-e7a2-5fda-a5c7-93efd671d2ff
-- title:
--   Finite models of a cover of curves
-- statement:
--   Let $P$ and $Y$ be smooth proper integral curves over $k$, $U$ open in $P$ and in $Q$, and $p:Q\to Y$ finite with $U\to Y$ dominant. There is a finite $r:P\to Q$ extending the identity of $U$ such that $r\circ p$ is finite, flat, of finite presentation and dominant.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.exists_chartCurve_finiteModelRefinement {k : Type} [Field k]
    {U P Q Y : Scheme.{0}} [IsIntegral U] [IsIntegral P] [IsIntegral Y]
    (cP : P ⟶ Spec (.of k)) [IsProper cP] [SmoothOfRelativeDimension 1 cP]
    (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY]
    (j : U ⟶ P) (j' : U ⟶ Q) [IsOpenImmersion j] [IsOpenImmersion j']
    (p : Q ⟶ Y) [IsFinite p] [IsDominant (j' ≫ p)]
    (h : j' ≫ p ≫ cY = j ≫ cP) :
    ∃ r : P ⟶ Q, IsPullback (𝟙 U) j j' r ∧ (r ≫ p) ≫ cY = cP ∧
      IsFinite r ∧ IsFinite (r ≫ p) ∧ Flat (r ≫ p) ∧
      LocallyOfFinitePresentation (r ≫ p) ∧ IsDominant (r ≫ p) := by sorry
