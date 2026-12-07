-- Prove2me | Theorems.hex_d3.hex_ec.Thm_WeilConjectures_Etale_lerayShriekCorner_open_zero_tail_sheaf
-- name    : WeilConjectures.Etale.lerayShriekCorner_open_zero_tail_sheaf
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T09:02:11.763906+00:00
-- url     : https://prove2.me/theorems/d3ecdb51-65a8-5a39-bf26-c2462e081dca
-- title:
--   End of the corner computation with trivial first step, on a sheaf
-- statement:
--   Let $\iota:X\to Y$ and $k:Y\to Q$ be open immersions of schemes, $q:Q\to S$ a morphism, $F$ an abelian étale sheaf on $X$ and $n\in\mathbb N$. Write $\iota_!$, $k_!$ for extension by zero, $S_0$ for the inclusion of sheaves as complexes in degree $0$, $H^0$ for the degree-zero cohomology, and $R^n(k,q)_!$ for $R^nq_*\circ k_!$. Apply $R^nq_*$ to the composite $S_0(\iota_!F)\cong \iota_!S_0F$ (exchange of $\iota_!$ and $k_!$ with the derived pullback), the inverse of $R\mathrm{id}_*\cong\mathrm{id}$, the exactness isomorphisms of $\iota_!$ and $k_!$ with $S_0$, and the readings $H^0S_0\cong\mathrm{id}$ and $R^0\mathrm{id}_*\cong\mathrm{id}$; then follow with the identification $R^nq_*\circ k_!\cong R^n(k,q)_!$ at $R^{2\cdot0}(\iota,\mathrm{id})_!F$. The result equals the identification $R^nq_*\circ(\iota\circ k)_!\cong R^n(\iota\circ k,q)_!$ at $F$, followed by $R^nq_*$ of $(\iota\circ k)_!\cong k_!\iota_!$ and by $R^n(k,q)_!$ of the reading $\iota_!F\cong R^0\mathrm{id}_*\iota_!F = R^{2\cdot 0}(\iota,\mathrm{id})_!F$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, 5.1.8 and 5.1.5. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_db.hex_42.Def_WeilConjectures_Etale_RfShriekObjIso

attribute [local instance] WeilConjectures.Etale.r2cShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso shriekHigherNatIso)
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayShriekCorner_open_zero_tail_sheaf {X Y S Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k]
    (q : Q ⟶ S) (F : SmallEtaleAbelianSheaf X) (n : ℕ) :
    (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map ((derivedPush q).map
        ((pPSC ι k).hom.app ((Sp (SmallEtaleAbelianSheaf X) 0).obj F) ≫
          (pullPlus (shriek k)).map ((pushIdPlus Y).inv.app ((pullPlus (shriek ι)).obj ((Sp _ 0).obj F))) ≫
          (pullPlus (shriek k)).map (((pushIdPlus Y).app ((pullPlus (shriek ι)).obj ((Sp _ 0).obj F)) ≪≫
            (exactPlusSingleNatIso (shriek ι) 0).app F).hom) ≫
          (exactPlusSingleNatIso (shriek k) 0).hom.app ((shriek ι).obj F) ≫
          (Sp (SmallEtaleAbelianSheaf Q) 0).map
            ((shriek k).map ((sH 0 : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((shriek ι).obj F))) ≫
          (exactPlusSingleNatIso (shriek k) 0).inv.app
            ((Hp (SmallEtaleAbelianSheaf Y) 0).obj ((Sp (SmallEtaleAbelianSheaf Y) 0).obj ((shriek ι).obj F))) ≫
          (pullPlus (shriek k)).map ((Sp (SmallEtaleAbelianSheaf Y) 0).map
            ((sH 0 : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj F))) ≫
          (pullPlus (shriek k)).map ((Sp (SmallEtaleAbelianSheaf Y) 0).map
            ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj F))))) ≫
      (shriekHigherNatIso k q n).hom.app ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj F) =
    (shriekHigherNatIso (ι ≫ k) q n).hom.app F ≫
      (higherDirectImage q n).map ((shriekCompIso ι k).hom.app F) ≫
      (RfShriek.higher k q n).map
        ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj F) ≫
          (rfShriekZeroObjIso ι F).inv) := by sorry
