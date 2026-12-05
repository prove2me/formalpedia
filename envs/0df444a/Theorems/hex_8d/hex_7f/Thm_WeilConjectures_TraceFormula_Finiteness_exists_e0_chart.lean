-- Prove2me | Theorems.hex_8d.hex_7f.Thm_WeilConjectures_TraceFormula_Finiteness_exists_e0_chart
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_e0_chart
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:45:33.432155+00:00
-- url     : https://prove2.me/theorems/8d7f5cf5-1694-55f2-b34b-3a371514b461
-- title:
--   Generic goodness on one chart after a high Frobenius twist
-- statement:
--   Let $A$ be a domain over a perfect field, $a\ne0$ with $A_a$ integrally closed, and $g\in A[X]$ cutting out, after every base change making $a$ invertible, the complement of $D_0$ in the standard chart $(i,j)$ of $\mathbb P^1$. There is $e_0$ such that for every $e\ge e_0$, over the radicial data `radicialDataFrob K A ha e`: every point of `XB` over the chart and over the generic point has a neighbourhood smooth of relative dimension 1, and every such point of the boundary `ZB` has a neighbourhood étale over the base.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_a6.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssembly

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ULift.algebra' Polynomial.algebra WeilConjectures.TraceFormula.Finiteness.algPolyMap WeilConjectures.TraceFormula.Finiteness.algC0
variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p] [IsIntegral U']

theorem WeilConjectures.TraceFormula.Finiteness.exists_e0_chart (i j : Fin 2) (hij : i ≠ j) {a : A} (ha : a ≠ 0)
    [IsIntegrallyClosed (Localization.Away a)] (g : A[X])
    (hg : ∀ (B : Type) [CommRing B] [Algebra A B], IsUnit (algebraMap A B a) →
      (chartι (ULift.{0} ℤ) B i j hij) ⁻¹' Set.range (jB i0 B) =
        {x | g.map (algebraMap A B) ∉ x.asIdeal}) :
    ∃ e0 : ℕ, ∀ e ≥ e0,
      (∀ x : XB i0 p (radicialDataFrob K A ha e).A',
        πB i0 p _ x ∈ Set.range (cB i j hij (radicialDataFrob K A ha e).A') →
        ((hB i0 p _).base x).asIdeal = ⊥ →
        ∃ V : (XB i0 p (radicialDataFrob K A ha e).A').Opens, x ∈ V ∧
          SmoothOfRelativeDimension 1 (V.ι ≫ hB i0 p _)) ∧
      (∀ z : ZB i0 p (radicialDataFrob K A ha e).A',
        πB i0 p _ (iZB i0 p _ z) ∈ Set.range (cB i j hij (radicialDataFrob K A ha e).A') →
        ((iZB i0 p _ ≫ hB i0 p _).base z).asIdeal = ⊥ →
        ∃ V : (ZB i0 p (radicialDataFrob K A ha e).A').Opens, z ∈ V ∧
          Etale (V.ι ≫ iZB i0 p _ ≫ hB i0 p _)) := by sorry
