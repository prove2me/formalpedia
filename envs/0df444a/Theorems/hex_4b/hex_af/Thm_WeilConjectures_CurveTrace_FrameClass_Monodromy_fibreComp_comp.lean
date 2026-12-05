-- Prove2me | Theorems.hex_4b.hex_af.Thm_WeilConjectures_CurveTrace_FrameClass_Monodromy_fibreComp_comp
-- name    : WeilConjectures.CurveTrace.FrameClass.Monodromy.fibreComp_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:14:32.881146+00:00
-- url     : https://prove2.me/theorems/4baf4d2b-216b-507b-91ed-f7de8f816c1d
-- title:
--   Points of étale neighbourhoods under a composite
-- statement:
--   For $f:Y\to X$, $g:Z\to Y$ (universe $0$), a geometric point $s$ of $Z$ with separably closed field and an étale $V$ over $X$, transporting a lift of $s$ to $V$ along base change by $g\circ f$ or successively by $f$ then $g$ gives the same lift.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
variable {X Y Z : Scheme.{0}}
  (f : Y ⟶ X)
  (g : Z ⟶ Y)
  (s : Spec (.of Ω) ⟶ Z)

theorem WeilConjectures.CurveTrace.FrameClass.Monodromy.fibreComp_comp (V : X.Etale)
    (x : (Scheme.pointSmallEtale ((s ≫ g) ≫ f)).fiber.obj V) :
    (Scheme.pointSmallEtale s).fiber.map ((CohPb.bcComp g f).hom.app V)
      (fiberCompEquiv (g ≫ f) s V
        (Over.homMk x.left ((Over.w x).trans (Category.assoc s g f)))) =
    fiberCompEquiv g s ((smallEtaleBaseChange f).obj V) (fiberCompEquiv f (s ≫ g) V x) := by sorry
