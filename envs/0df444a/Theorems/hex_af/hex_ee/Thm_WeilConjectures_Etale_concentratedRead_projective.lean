-- Prove2me | Theorems.hex_af.hex_ee.Thm_WeilConjectures_Etale_concentratedRead_projective
-- name    : WeilConjectures.Etale.concentratedRead_projective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T04:21:30.911481+00:00
-- url     : https://prove2.me/theorems/afee12b5-97bc-5589-b932-1f56c892eb92
-- title:
--   Degree-zero reading of a concentrated Leray input (projective composition case)
-- statement:
--   For an open immersion $i:U\to M$, a finite morphism $r:M\to Y$, an open immersion $k:Y\to Q$ and the constant level complexes $\mathbb Z/\ell^{\nu+1}$ on $U$, the Leray input $k_!R(r\circ i)_!$ is concentrated in degree $0$, and its degree-zero reading is the composite of the degree-zero comparison isomorphisms of $k_!$, $r_*$ and $i_!$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Degree-zero reading of the Leray projective composition isomorphism with finite middle step”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.3, 5.1.4 and 5.1.8 (a), pp. 214–219, and Definition 6.1.2, p. 259. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
import Theorems.hex_54.hex_7c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isGE
import Mathlib
import Definitions.hex_43.hex_ba.Def_WeilConjectures_Etale_O3A413CTDefs

attribute [local instance] WeilConjectures.Etale.c13tShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.concentratedRead_projective (ℓ : ℕ) [Fact ℓ.Prime] {U M Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] (ν : ℕ) :
    let E' := constantLevelComplex ℓ U ⋙ lerayShriekAb i r
    let L := E' ⋙ pullPlus (shriek k)
    letI : ∀ ν : ℕ, (L.obj ν).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r k
    letI : ∀ ν : ℕ, (L.obj ν).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r k
    let Λ := (CurveTr.Dsh ℓ U).obj ν
    (concentratedDiagramIso L 0).hom.app ν ≫
      (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
        (shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app Λ)) =
    (pullPlus (shriek k)).map ((derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj Λ)) ≫
      (exactPlusSingleNatIso (shriek k) 0).hom.app ((smallEtalePushforward r).obj ((shriek i).obj Λ)) ≫
      (Sp _ 0).map ((shriek k).map ((higherDirectImageZeroIso r).inv.app ((shriek i).obj Λ))) := by sorry
