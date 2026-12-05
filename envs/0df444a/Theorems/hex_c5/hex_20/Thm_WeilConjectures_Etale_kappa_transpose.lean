-- Prove2me | Theorems.hex_c5.hex_20.Thm_WeilConjectures_Etale_kappa_transpose
-- name    : WeilConjectures.Etale.kappa_transpose
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:13:24.884455+00:00
-- url     : https://prove2.me/theorems/c520f1a6-8749-54f8-9288-5dc19cc83b5d
-- title:
--   The restriction exchange for the square $(1,1,j,j)$ is trivial
-- statement:
--   Let $j:X\to P$ be an open and closed immersion, $H$ the cartesian square $j\circ1=j\circ1$ and $G$ an abelian étale sheaf on $X$. The unit of the restriction adjunction for $1_X$ at $G$, followed by $(1_X)_*$ of: $1_*\cong\mathrm{id}$ (inverse), the inverse of the cartesian identification $j^*j_*\cong(1)_*(1)^*$ (`restrCartesianPushforwardIso`) and the identification `ShriekFin.rho j`, equals the inverse of $1_*\cong\mathrm{id}$ at $G$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111 (pseudofunctors: composition isomorphisms with unit and associativity conditions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_4e.hex_7d.Def_WeilConjectures_Etale_ShriekFiniteEtale

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.kappa_transpose {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j]
    (H : IsPullback (𝟙 X) (𝟙 X) j j) (G : SmallEtaleAbelianSheaf X) :
    (restrAdj (𝟙 X)).unit.app G ≫ (smallEtalePushforward (𝟙 X)).map
      ((smallEtalePushforwardId X).inv.app ((restr (𝟙 X)).obj G) ≫
        (restrCartesianPushforwardIso j j (𝟙 X) (𝟙 X) H.flip).inv.app G ≫ (ShriekFin.rho j).hom.app G) =
      (smallEtalePushforwardId X).inv.app G := by sorry
