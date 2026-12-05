-- Prove2me | Theorems.hex_4c.hex_0f.Thm_WeilConjectures_TraceFormula_Glue_GoodV_of_bounded
-- name    : WeilConjectures.TraceFormula.Glue.GoodV.of_bounded
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:45.969122+00:00
-- url     : https://prove2.me/theorems/4c0ff933-9736-5e40-b3e7-d3c5087bc182
-- title:
--   Vanishing over a closed subset for bounded complexes
-- statement:
--   Assume `GoodV` holds for $G[0]$ whenever `VanishOver g iZ G`. Then for every $d$ and every $K$ concentrated in degrees $[a,a+d]$ whose cohomology objects satisfy `VanishOver`, `GoodV g iZ K` holds.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_af.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanish

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Glue
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open FiniteFields.Etale Opposite Abelian ZeroObject
open WeilConjectures.Etale
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {X Y Z : Scheme.{0}} (g : X ⟶ Y) (iZ : Z ⟶ Y)
variable {g iZ}

theorem WeilConjectures.TraceFormula.Glue.GoodV.of_bounded (h0 : ∀ G, VanishOver g iZ G →
      GoodV g iZ ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) :
    ∀ (d : ℕ) (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (a : ℤ), K.IsGE a →
      K.IsLE (a + d) →
      (∀ i, a ≤ i → i ≤ a + d → VanishOver g iZ ((DerivedCategory.Plus.homologyFunctor _ i).obj K)) →
      GoodV g iZ K := by sorry
