-- Prove2me | Theorems.hex_70.hex_45.Thm_WeilConjectures_TraceFormula_Proj_isTorsion_homology_push
-- name    : WeilConjectures.TraceFormula.Proj.isTorsion_homology_push
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:50.355432+00:00
-- url     : https://prove2.me/theorems/70453799-1f6f-5103-a5ec-89ef1676f75b
-- title:
--   Higher direct images of torsion sheaves along the projective line
-- statement:
--   If $F$ is a torsion sheaf on the projective line over $W$, every cohomology sheaf of $R(\pi)_*F$ is torsion.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d7.hex_40.Def_WeilConjectures_TraceFormula_ProjP1N

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.Etale.LambdaInj
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {W : Scheme.{0}} [CompactSpace W] [QuasiSeparatedSpace W]
  {F : SmallEtaleAbelianSheaf (P1W W)} (R : InjectiveResolution F)

theorem WeilConjectures.TraceFormula.Proj.isTorsion_homology_push (hF : HenselPair.IsTorsionSheaf F) (i : ℤ) :
    HenselPair.IsTorsionSheaf
      ((homologyFunctor _ i).obj (Q.obj ((cxPush (P1W.π W)).obj R.cochainComplex))) := by sorry
