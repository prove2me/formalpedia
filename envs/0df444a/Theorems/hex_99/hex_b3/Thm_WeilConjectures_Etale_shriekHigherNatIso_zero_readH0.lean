-- Prove2me | Theorems.hex_99.hex_b3.Thm_WeilConjectures_Etale_shriekHigherNatIso_zero_readH0
-- name    : WeilConjectures.Etale.shriekHigherNatIso_zero_readH0
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T11:32:22.952674+00:00
-- url     : https://prove2.me/theorems/99b35276-d3b0-5e09-8498-ca3ef7a4b9d2
-- title:
--   Degree-zero reading of compactly supported direct image through an open immersion
-- statement:
--   Let $j:X\to P$ be an open immersion, $p:P\to S$ any morphism and $\Lambda$ an abelian étale sheaf on $X$. In degree $2\cdot0$, the identification $R^0(j,p)_!\Lambda\cong H^0(Rp_*(j_!\Lambda)[0])$ (`shriekHigherNatIso`) followed by $R^0p_*\cong p_*$ equals $H^0(Rp_*\varepsilon_j)$ followed by $\rho_p$ at $j_!\Lambda$.
--   $\rho_F$ denotes the reading $H^0(R^+F(M[0]))\cong R^0F(M)\cong F(M)$ of a left exact functor in degree $0$ (`rightDerivedPlusReadNatIso`, `rightDerivedZeroIsoSelf`), and $\varepsilon$ the identification of an exact functor with single complexes (`exactPlusSingleNatIso`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.3, 5.1.4 and 5.1.8 (a), pp. 214–219, and Definition 6.1.2, p. 259. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_41.Def_WeilConjectures_Etale_ShriekHigherNatIsoZeroReadH0Defs

attribute [local instance] WeilConjectures.Etale.znhShriekLimits

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.shriekHigherNatIso_zero_readH0 {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    (Λ : SmallEtaleAbelianSheaf X) :
    (shriekHigherNatIso j p (2 * 0)).hom.app Λ ≫ (higherDirectImageZeroIso p).hom.app ((shriek j).obj Λ) =
      (Hp _ (((2 * 0 : ℕ)) : ℤ)).map ((derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app Λ)) ≫
        (rightDerivedPlusReadNatIso (smallEtalePushforward p) (2 * 0)).hom.app ((shriek j).obj Λ) ≫
        (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app ((shriek j).obj Λ) := by sorry
