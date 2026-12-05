-- Prove2me | Theorems.hex_b0.hex_d1.Thm_WeilConjectures_Etale_openProperRestrictIso_zero
-- name    : WeilConjectures.Etale.openProperRestrictIso_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:14:13.983088+00:00
-- url     : https://prove2.me/theorems/b0d1e2e3-f9e1-524a-a5aa-822bf7d05870
-- title:
--   The restriction of the derived open–proper exchange in degree zero
-- statement:
--   For a cartesian square $(t,r,p,k)$ with $t$, $k$ open and $r$, $p$ finite and an open $i$, the derived exchange applied to $F[0]$ and read through the exact comparisons is the exchange of sheaves (`sq10Restrict`) placed in degree $0$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6, pp. 215–216; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, (5.1.3.2), p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_2e.hex_ec.Def_WeilConjectures_Etale_OpenProperRestrictIsoZeroDefs

attribute [local instance] WeilConjectures.Etale.sq10cShriekFiniteLimits

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.openProperRestrictIso_zero {U M P Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (r : M ⟶ Y) [IsFinite r] (p : P ⟶ Q) [IsFinite p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t r p k) (F : SmallEtaleAbelianSheaf U) :
    let SU := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0
    let SM := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf M) 0
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let SY := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf Y) 0
    let G := (shriek i).obj F
    let G' := (shriek (i ≫ t)).obj F
    let ur := (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app (SM.obj G) ≫
      (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app G
    let up := (rightDerivedExactNatIso (smallEtalePushforward p)).hom.app (SP.obj G') ≫
      (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app G'
    (OpenProperExchange.openProperRestrictIso t r p k H i).hom.app (SU.obj F) ≫
        (derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app F) ≫ ur =
      (pullPlus (restr k)).map ((derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).hom.app F) ≫ up) ≫
        (exactPlusSingleNatIso (restr k) 0).hom.app ((smallEtalePushforward p).obj G') ≫
        SY.map ((sq10Restrict i t r p k H).inv.app F ≫ (higherDirectImageZeroIso r).hom.app G) := by sorry
