-- Prove2me | Theorems.hex_ca.hex_28.Thm_WeilConjectures_Etale_clopenIso_comp_app
-- name    : WeilConjectures.Etale.clopenIso_comp_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:38.5795+00:00
-- url     : https://prove2.me/theorems/ca286369-ede7-59fe-9163-9abbace75627
-- title:
--   The identification $j_!\cong j_*$ for open and closed immersions is compatible with composition
-- statement:
--   Let $f:U\to V$ and $g:V\to P$ be open and closed immersions and $N$ an abelian étale sheaf on $U$. The identification $(gf)_!N\cong(gf)_*N$ (`clopenIso`) equals the composite of $(gf)_!\cong g_!f_!$ (`shriekCompIso`), $g_!$ of $f_!N\cong f_*N$, $g_!f_*N\cong g_*f_*N$, and $g_*f_*\cong(gf)_*$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Definition 6.1.2, p. 259. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111 (pseudofunctors: composition isomorphisms with unit and associativity conditions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.clopenIso_comp_app {U V P : Scheme.{0}} (f : U ⟶ V) [IsOpenImmersion f] [IsClosedImmersion f]
    (g : V ⟶ P) [IsOpenImmersion g] [IsClosedImmersion g] (N : SmallEtaleAbelianSheaf U) :
    (ShriekFin.clopenIso (f ≫ g)).hom.app N =
      (shriekCompIso f g).hom.app N ≫ (shriek g).map ((ShriekFin.clopenIso f).hom.app N) ≫
        (ShriekFin.clopenIso g).hom.app ((smallEtalePushforward f).obj N) ≫
        (smallEtalePushforwardComp f g).hom.app N := by sorry
