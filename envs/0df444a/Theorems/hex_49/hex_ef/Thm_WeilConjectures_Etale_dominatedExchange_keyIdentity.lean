-- Prove2me | Theorems.hex_49.hex_ef.Thm_WeilConjectures_Etale_dominatedExchange_keyIdentity
-- name    : WeilConjectures.Etale.dominatedExchange_keyIdentity
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T02:57:38.980298+00:00
-- url     : https://prove2.me/theorems/49eff4e6-ec27-5f43-83e3-5e4529735e0c
-- title:
--   Key identity in $D^+(Q)$ for the dominated square
-- statement:
--   Let $u:X\to W$, $k:X\to Q$ be open immersions and $a:W\to Q$ with $u$, $k$, $a$ forming a cartesian square over $1_X$. On the constant level $\Lambda_\nu$, $k_!^+$ of the identification $R(1_X,1_X)_!\Lambda\cong\Lambda$, followed by the exact comparison of $k_!$ and the normalized exchange placed in degree $0$, equals the concentrated diagonal followed by the degree-zero exchange `sq10Exchange` placed in degree $0$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.3, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5 (5.1.5.2, 5.1.5.3), p. 215. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
import Theorems.hex_54.hex_7c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isGE
import Mathlib
import Definitions.hex_ca.hex_39.Def_WeilConjectures_Etale_DominatedExchangeKeyIdentityDefs

attribute [local instance] WeilConjectures.Etale.ratEKShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.dominatedExchange_keyIdentity (ℓ : ℕ) [Fact ℓ.Prime] {X W Q : Scheme.{0}} (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q)
    (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k) (ν : ℕ) :
    let E' := constantLevelComplex ℓ X ⋙ lerayShriekAb (𝟙 X) (𝟙 X)
    let L := E' ⋙ pullPlus (shriek k)
    letI : ∀ ν : ℕ, (L.obj ν).IsLE 0 := constantFiniteLerayInput_isLE ℓ (𝟙 X) (𝟙 X) k
    letI : ∀ ν : ℕ, (L.obj ν).IsGE 0 := constantFiniteLerayInput_isGE ℓ (𝟙 X) (𝟙 X) k
    let Λ := (CurveTr.Dsh ℓ X).obj ν
    (pullPlus (shriek k)).map ((Functor.isoWhiskerRight (shriekIdPlus X) (derivedPush (𝟙 X)) ≪≫
          Functor.leftUnitor _ ≪≫ pushIdPlus X).hom.app ((Sp _ 0).obj Λ)) ≫
        (exactPlusSingleNatIso (shriek k) 0).hom.app Λ ≫
        (Sp _ 0).map ((shriek k).map ((shriekIdIso X).inv.app Λ ≫
            (smallEtalePushforwardId X).inv.app ((shriek (𝟙 X)).obj Λ) ≫
            (higherDirectImageZeroIso (𝟙 X)).inv.app ((shriek (𝟙 X)).obj Λ)) ≫
          (sq10Exchange (𝟙 X) u (𝟙 X) a k H).app Λ) =
      (concentratedDiagramIso L 0).hom.app ν ≫
        (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
          (shriek k).map ((shriekHigherNatIso (𝟙 X) (𝟙 X) (2 * 0)).hom.app Λ) ≫
          (sq10Exchange (𝟙 X) u (𝟙 X) a k H).app Λ) := by sorry
