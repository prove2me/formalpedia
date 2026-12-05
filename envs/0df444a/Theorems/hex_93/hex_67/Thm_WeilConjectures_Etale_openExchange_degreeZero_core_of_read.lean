-- Prove2me | Theorems.hex_93.hex_67.Thm_WeilConjectures_Etale_openExchange_degreeZero_core_of_read
-- name    : WeilConjectures.Etale.openExchange_degreeZero_core_of_read
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T18:14:03.685127+00:00
-- url     : https://prove2.me/theorems/93670892-2d1f-57b2-9f94-3412df72e836
-- title:
--   The open–proper exchange in degree zero, core identity, given the concentrated reading
-- statement:
--   For a cartesian square $(t,r,p,k)$ with $t$, $k$ open, $r$, $p$ finite, an open $i$ and $\Lambda$, the derived exchange in degree zero composed with the exact comparisons is the exchange of sheaves (`sq10Exchange`) placed in degree $0$.
--
--   **Formalization Note.** Same assertion as `openExchange_degreeZero_core`, under the additional hypothesis that the concentrated reading in degree $0$ (the statement of `concentratedRead`, written with the same local definitions) holds; `openExchange_degreeZero_core` follows by applying this statement to `concentratedRead`.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6, pp. 215–216; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, (5.1.3.2), p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
import Definitions.hex_f7.hex_a4.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchangeHeavy
import Theorems.hex_98.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelComplex_isLevel
import Theorems.hex_8b.hex_ab.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isLE
import Theorems.hex_54.hex_7c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isGE
import Mathlib
import Definitions.hex_4c.hex_d8.Def_WeilConjectures_Etale_OpenExchangeDegreeZeroCoreDefs

attribute [local instance] WeilConjectures.Etale.sq10dShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.openExchange_degreeZero_core_of_read {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {U M P Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ Y) [IsFinite r] (p : P ⟶ Q) [IsFinite p] (hpP : LocallyProjective K p)
    (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t r p k) (ν : ℕ) :
    let E' := constantLevelComplex ℓ U ⋙ lerayShriekAb i r
    let L := E' ⋙ pullPlus (shriek k)
    letI : ∀ ν : ℕ, (L.obj ν).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r k
    letI : ∀ ν : ℕ, (L.obj ν).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r k
    let Λ := (CurveTr.Dsh ℓ U).obj ν
    let F := (shriek (i ≫ t)).obj Λ
    ((concentratedDiagramIso L 0).hom.app ν ≫
      (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
        (shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app Λ)) =
    (pullPlus (shriek k)).map ((derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj Λ)) ≫
      (exactPlusSingleNatIso (shriek k) 0).hom.app ((smallEtalePushforward r).obj ((shriek i).obj Λ)) ≫
      (Sp _ 0).map ((shriek k).map ((higherDirectImageZeroIso r).inv.app ((shriek i).obj Λ)))) →
    (derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app Λ) ≫
      (lerayOpenExchangeNatIso t r p hpP k H i (constantLevelComplex ℓ U)
        (constantLevelComplex_isLevel ℓ U)).inv.app ν ≫
      (concentratedDiagramIso L 0).hom.app ν ≫
      (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
        (shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app Λ) ≫ (sq10Exchange i t r p k H).app Λ) =
    (rightDerivedExactNatIso (smallEtalePushforward p)).hom.app ((Sp _ 0).obj F) ≫
      (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app F := by sorry
