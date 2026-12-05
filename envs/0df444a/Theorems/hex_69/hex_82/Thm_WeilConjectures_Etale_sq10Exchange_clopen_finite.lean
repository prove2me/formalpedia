-- Prove2me | Theorems.hex_69.hex_82.Thm_WeilConjectures_Etale_sq10Exchange_clopen_finite
-- name    : WeilConjectures.Etale.sq10Exchange_clopen_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:50.286624+00:00
-- url     : https://prove2.me/theorems/6982e4e9-6cae-5dda-9c37-a0210fcf1fc1
-- title:
--   The exchange map of the square $(1,s,sk,k)$ for an open and closed immersion $k$
-- statement:
--   Let $v:U\to M$ be an open immersion, $s:M\to X$, $k:X\to Q$ an open and closed immersion, $H$ the cartesian square $(sk)\circ1=k\circ s$ and $F$ an abelian étale sheaf on $U$. The exchange map `sq10Exchange v 𝟙 s (s ≫ k) k H` at $F$ equals $k_!$ of $R^0s_*\cong s_*$ on $v_!F$, followed by $k_!\cong k_*$ (`clopenIso`), $k_*s_*\cong(ks)_*$ and $(ks)_*$ of the inverse identifications $v_!F\cong1_!v_!F\cong(1v)_!F$.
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

theorem WeilConjectures.Etale.sq10Exchange_clopen_finite {U M X Q : Scheme.{0}} (v : U ⟶ M) [IsOpenImmersion v] (s : M ⟶ X)
    (k : X ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k] (H : IsPullback (𝟙 M) s (s ≫ k) k)
    (F : SmallEtaleAbelianSheaf U) :
    (sq10Exchange v (𝟙 M) s (s ≫ k) k H).app F =
      (shriek k).map ((higherDirectImageZeroIso s).hom.app ((shriek v).obj F)) ≫
        (ShriekFin.clopenIso k).hom.app ((smallEtalePushforward s).obj ((shriek v).obj F)) ≫
        (smallEtalePushforwardComp s k).hom.app ((shriek v).obj F) ≫
        (smallEtalePushforward (s ≫ k)).map ((shriekIdIso M).inv.app ((shriek v).obj F) ≫
          (shriekCompIso v (𝟙 M)).inv.app F) := by sorry
