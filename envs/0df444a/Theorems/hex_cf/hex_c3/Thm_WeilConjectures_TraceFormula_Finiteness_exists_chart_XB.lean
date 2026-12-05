-- Prove2me | Theorems.hex_cf.hex_c3.Thm_WeilConjectures_TraceFormula_Finiteness_exists_chart_XB
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_chart_XB
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:02.690892+00:00
-- url     : https://prove2.me/theorems/cfc342f7-1a25-55d3-8591-2f50baf9082e
-- title:
--   The normalization over a chart is the spectrum of an integral closure
-- statement:
--   Given $g'$ cutting out the complement of $D_0$ in the chart `cB` over $B'$, there is an open immersion from $\operatorname{Spec}$ of the integral closure of $B'[X]$ in $B'[X]\otimes_{B_0[X]}$`C0` into `XB` over $B'$, with image the preimage of the chart, compatible with the maps to $\mathbb P^1$, meeting the cover where $g'$ does not vanish; the integral closure is finite when `πB` is, and the tensor product is a domain when the cover is integral and nonempty.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessRadGenChart

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ULift.algebra'
variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B']
attribute [local instance] WeilConjectures.TraceFormula.Finiteness.algPolyMap WeilConjectures.TraceFormula.Finiteness.algC0

theorem WeilConjectures.TraceFormula.Finiteness.exists_chart_XB (g' : B'[X])
    (hg' : (cB i j hij B') ⁻¹' Set.range (jB i0 B') = {x | g' ∉ x.asIdeal}) :
    ∃ ι : Spec (.of (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))) ⟶ XB i0 p B',
      IsOpenImmersion ι ∧ Set.range ι = πB i0 p B' ⁻¹' Set.range (cB i j hij B') ∧
      ι ≫ πB i0 p B' = Spec.map (CommRingCat.ofHom (algebraMap B'[X]
        (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)))) ≫ cB i j hij B' ∧
      ι ⁻¹' Set.range (toNormB i0 p B') = {x | algebraMap B'[X]
        (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) g' ∉ x.asIdeal} ∧
      (IsFinite (πB i0 p B') → (algebraMap B'[X]
        (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))).Finite) ∧
      (AlgebraicGeometry.IsIntegral (U'B i0 p B') →
        Nonempty (Spec (.of (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))) →
        IsDomain (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) := by sorry
