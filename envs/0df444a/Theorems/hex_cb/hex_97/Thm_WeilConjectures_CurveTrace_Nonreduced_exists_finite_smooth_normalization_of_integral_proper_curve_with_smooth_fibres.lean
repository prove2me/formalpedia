-- Prove2me | Theorems.hex_cb.hex_97.Thm_WeilConjectures_CurveTrace_Nonreduced_exists_finite_smooth_normalization_of_integral_proper_curve_with_smooth_fibres
-- name    : WeilConjectures.CurveTrace.Nonreduced.exists_finite_smooth_normalization_of_integral_proper_curve_with_smooth_fibres
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:37.829155+00:00
-- url     : https://prove2.me/theorems/cb971080-fa63-5201-8010-a12f6b53c26a
-- title:
--   The normalization of an integral proper curve, with surjectivity and trivial fibres over the smooth locus
-- statement:
--   Same as `exists_finite_smooth_normalization_of_integral_proper_curve`, with in addition $v$ surjective and, for every field $\Omega$ and every point $s:\operatorname{Spec}\Omega\to Y$ in the smooth locus of $Y\to\operatorname{Spec}k$, at most one point in the fibre of $v$ over $s$ (`FibPt v s` is a subsingleton).
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 33.27.1 (tag 0BXR), p. 49; Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 33.27.2 (tag 0GK4), p. 49. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.exists_finite_smooth_normalization_of_integral_proper_curve_with_smooth_fibres
    {k : Type} [Field k] [IsAlgClosed k] {Y : Scheme.{0}} [IsIntegral Y]
    (c : Y ⟶ Spec (.of k)) [IsProper c] (hdim : topologicalKrullDim Y = 1) :
    ∃ (N : Scheme.{0}) (v : N ⟶ Y) (_ : IsIntegral N),
      IsFinite v ∧ IsProper (v ≫ c) ∧ SmoothOfRelativeDimension 1 (v ≫ c) ∧
      v (genericPoint N) = genericPoint Y ∧ IsIso (v.residueFieldMap (genericPoint N))
      ∧ Function.Surjective v
      ∧ (∀ (Ω : Type) [Field Ω] (s : Spec (.of Ω) ⟶ Y),
        s default ∈ c.smoothLocus → Subsingleton (FibPt v s)) := by sorry
