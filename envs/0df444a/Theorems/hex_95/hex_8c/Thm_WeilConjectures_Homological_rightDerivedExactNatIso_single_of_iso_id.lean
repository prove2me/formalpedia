-- Prove2me | Theorems.hex_95.hex_8c.Thm_WeilConjectures_Homological_rightDerivedExactNatIso_single_of_iso_id
-- name    : WeilConjectures.Homological.rightDerivedExactNatIso_single_of_iso_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:04:51.762405+00:00
-- url     : https://prove2.me/theorems/958c436c-8565-5f99-aa90-079465cf521b
-- title:
--   Derived functor of an exact functor isomorphic to the identity, on single complexes
-- statement:
--   Let $\mathcal A$ be an abelian category with a derived category, $F:\mathcal A\to\mathcal A$ an exact additive functor and $\alpha:F\cong\mathrm{id}$. For every object $G$ and $n\in\mathbb Z$, on the single complex $G[-n]$: the identification $R^+F\cong F$ of the derived functor of an exact functor (`rightDerivedExactNatIso F`), followed by the identification $F(G[-n])\cong(FG)[-n]$ and by $\alpha_G[-n]$, equals the composite $R^+F\cong R^+\mathrm{id}\cong\mathrm{id}\cong\mathrm{id}$ given by $\alpha$, the exact-functor identification for $\mathrm{id}$, and the identification of the derived identity (`ppId`).
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (the derived functor of an exact functor is computed termwise); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits

open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso rightDerivedOfNatIso exactPlusSingleNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat
variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [EnoughInjectives A]
local notation "ppId" => WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Homological.rightDerivedExactNatIso_single_of_iso_id (F : A ⥤ A) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (α : F ≅ 𝟭 A) (n : ℤ) (G : A) :
    (rightDerivedExactNatIso F).hom.app ((DerivedCategory.Plus.singleFunctor A n).obj G) ≫
        (exactPlusSingleNatIso F n).hom.app G ≫ (DerivedCategory.Plus.singleFunctor A n).map (α.hom.app G) =
      (rightDerivedOfNatIso α ≪≫ rightDerivedExactNatIso (𝟭 A) ≪≫ ppId A).hom.app
        ((DerivedCategory.Plus.singleFunctor A n).obj G) := by sorry
