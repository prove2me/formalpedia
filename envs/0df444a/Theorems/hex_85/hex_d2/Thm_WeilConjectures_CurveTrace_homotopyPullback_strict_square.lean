-- Prove2me | Theorems.hex_85.hex_d2.Thm_WeilConjectures_CurveTrace_homotopyPullback_strict_square
-- name    : WeilConjectures.CurveTrace.homotopyPullback_strict_square
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:51:50.635145+00:00
-- url     : https://prove2.me/theorems/85d288d6-84ba-58bd-a124-42c587ac1d99
-- title:
--   Comparison of a natural transformation on bounded-below homotopy categories with a strict pullback map
-- statement:
--   Let $S:\mathcal C\to\mathcal E$, $T:\mathcal C\to\mathcal D$, $R:\mathcal D\to\mathcal E$ be additive functors and $\alpha:S\to T\circ R$. For bounded-below complexes $K$, $L$, $H$ with $e:T(K)\cong L$ and $b:L\to H$, the map induced by $\alpha$ on homotopy categories, composed with $R(e)$ and $R(b)$, equals the class of the strict map `strictPullbackMap`.
-- source:
--   Auxiliary lemma of this formalization (homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors
import Definitions.hex_7b.hex_da.Def_WeilConjectures_CurveTrace_PerfectHomotopyPullbackFactors

open WeilConjectures
open WeilConjectures.CurveTrace
open CategoryTheory HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  (S : C ⥤ E) (T : C ⥤ D) (R : D ⥤ E) [S.Additive] [T.Additive] [R.Additive]
  (α : S ⟶ T ⋙ R) (K : CochainComplex.Plus C) (L H : CochainComplex.Plus D)
  (e : T.mapCochainComplexPlus.obj K ≅ L) (b : L ⟶ H)

theorem WeilConjectures.CurveTrace.homotopyPullback_strict_square :
    (DerivedResolution.mapHomotopyPlus α).app ((HomotopyCategory.Plus.quotient C).obj K) ≫
      ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (T ⋙ R))).app
        ((HomotopyCategory.Plus.quotient C).obj K)).inv ≫
      R.mapHomotopyCategoryPlus.map
        ((functorHomotopyPlusIso T K).hom ≫ (HomotopyCategory.Plus.quotient D).map e.hom) ≫
      R.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient D).map b) ≫
      (functorHomotopyPlusIso R H).hom =
    (functorHomotopyPlusIso S K).hom ≫ (HomotopyCategory.Plus.quotient E).map
      (strictPullbackMap S T R α K L H e b) := by sorry
