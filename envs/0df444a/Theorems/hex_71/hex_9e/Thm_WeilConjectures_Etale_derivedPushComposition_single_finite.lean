-- Prove2me | Theorems.hex_71.hex_9e.Thm_WeilConjectures_Etale_derivedPushComposition_single_finite
-- name    : WeilConjectures.Etale.derivedPushComposition_single_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:33:55.86777+00:00
-- url     : https://prove2.me/theorems/719ea4a8-61d5-5076-9fe1-f561abc9da36
-- title:
--   The derived composition of two finite pushforwards on single complexes in degree zero
-- statement:
--   Let $f:X\to Y$ and $g:Y\to S$ be finite and $F$ an abelian étale sheaf on $X$. The derived composition isomorphism $R(gf)_*\cong Rg_*Rf_*$ (`derivedPushCompositionNatIso`) on $F[0]$, followed by $Rg_*$ of the identification $Rf_*(F[0])\cong(f_*F)[0]$ and by $Rg_*((f_*F)[0])\cong(g_*f_*F)[0]$, equals $R(gf)_*(F[0])\cong((gf)_*F)[0]$ followed by the single complex of the inverse of $(gf)_*\cong g_*f_*$ (finite pushforwards are exact).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.3, 5.1.4 and 5.1.8 (a), pp. 214–219, and Definition 6.1.2, p. 259. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.derivedPushComposition_single_finite {X Y S : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] (g : Y ⟶ S) [IsFinite g]
    (F : SmallEtaleAbelianSheaf X) :
    let SX := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0
    let SY := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf Y) 0
    let SS := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf S) 0
    (derivedPushCompositionNatIso f g).hom.app (SX.obj F) ≫
        (derivedPush g).map ((rightDerivedExactNatIso (smallEtalePushforward f)).hom.app (SX.obj F) ≫
          (exactPlusSingleNatIso (smallEtalePushforward f) 0).hom.app F) ≫
        (rightDerivedExactNatIso (smallEtalePushforward g)).hom.app (SY.obj ((smallEtalePushforward f).obj F)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward g) 0).hom.app ((smallEtalePushforward f).obj F) =
      (rightDerivedExactNatIso (smallEtalePushforward (f ≫ g))).hom.app (SX.obj F) ≫
        (exactPlusSingleNatIso (smallEtalePushforward (f ≫ g)) 0).hom.app F ≫
        SS.map ((smallEtalePushforwardComp f g).inv.app F) := by sorry
