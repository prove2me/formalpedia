-- Prove2me | Theorems.hex_a7.hex_1b.Thm_WeilConjectures_Etale_sq10Exchange_clopen_trivial
-- name    : WeilConjectures.Etale.sq10Exchange_clopen_trivial
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:36.568137+00:00
-- url     : https://prove2.me/theorems/a71ba98e-58a5-53b4-ae28-19982551e492
-- title:
--   The exchange map of the square $(1,1,j,j)$ for an open and closed immersion
-- statement:
--   Let $j:X\to P$ be an open and closed immersion, $H$ the cartesian square $j\circ1=j\circ1$ and $F$ an abelian étale sheaf on $X$. The exchange map `sq10Exchange 𝟙 𝟙 𝟙 j j H` at $F$ equals $j_!$ of $R^0(1)_*1_!F\cong1_!F\cong F$, followed by $j_!F\cong j_*F$ (`clopenIso`) and $j_*$ of the inverse identifications $F\cong1_!F\cong1_!1_!F\cong(1\cdot1)_!F$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Definition 6.1.2, p. 259. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111 (pseudofunctors: composition isomorphisms with unit and associativity conditions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Mathlib
import Definitions.hex_8a.hex_c2.Def_WeilConjectures_Etale_Sq10Restrict

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.sq10Exchange_clopen_trivial {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j]
    (H : IsPullback (𝟙 X) (𝟙 X) j j) (F : SmallEtaleAbelianSheaf X) :
    (sq10Exchange (𝟙 X) (𝟙 X) (𝟙 X) j j H).app F =
      (shriek j).map ((higherDirectImageZeroIso (𝟙 X)).hom.app ((shriek (𝟙 X)).obj F) ≫
          (smallEtalePushforwardId X).hom.app ((shriek (𝟙 X)).obj F) ≫ (shriekIdIso X).hom.app F) ≫
        (ShriekFin.clopenIso j).hom.app F ≫
        (smallEtalePushforward j).map ((shriekIdIso X).inv.app F ≫
          (shriekIdIso X).inv.app ((shriek (𝟙 X)).obj F) ≫ (shriekCompIso (𝟙 X) (𝟙 X)).inv.app F) := by sorry
