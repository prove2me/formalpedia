-- Prove2me | Theorems.hex_8b.hex_08.Thm_WeilConjectures_Etale_shriekHigherNatIso_zero_read_prime
-- name    : WeilConjectures.Etale.shriekHigherNatIso_zero_read_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T11:33:02.124851+00:00
-- url     : https://prove2.me/theorems/8b08de9a-a2be-540d-a87a-12ab93540bbe
-- title:
--   Degree-zero reading of a map out of a finite compactly supported direct image, degree written $2(0+0)$
-- statement:
--   Same statement as `shriekHigherNatIso_zero_read`, with the degree written $2\cdot(0+0)$: for $j$ open, $p$ finite and $\Psi:p_*j_!\Lambda\to Z$, `shriekHigherNatIso j p (2 * (0 + 0))` followed by $R^0p_*\cong p_*$ and $\Psi$ equals $H^0$ of ($Rp_*\varepsilon_j$, the exact identification for $p_*$, $\Psi[0]$) followed by $H^0(Z[0])\cong Z$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.3, 5.1.4 and 5.1.8 (a), pp. 214–219, and Definition 6.1.2, p. 259. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_e5.hex_d8.Def_WeilConjectures_Etale_ShriekHigherNatIsoZeroReadDefs

attribute [local instance] WeilConjectures.Etale.c13rhShriekLimits

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.shriekHigherNatIso_zero_read_prime {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsFinite p]
    (Λ : SmallEtaleAbelianSheaf X) {Z : SmallEtaleAbelianSheaf S}
    (Ψ : (smallEtalePushforward p).obj ((shriek j).obj Λ) ⟶ Z) :
    (shriekHigherNatIso j p (2 * (0 + 0))).hom.app Λ ≫ (higherDirectImageZeroIso p).hom.app ((shriek j).obj Λ) ≫ Ψ =
      (Hp _ (((2 * (0 + 0) : ℕ)) : ℤ)).map ((derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward p)).hom.app ((Sp _ 0).obj ((shriek j).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app ((shriek j).obj Λ) ≫ (Sp _ 0).map Ψ) ≫
      (sH (((2 * (0 + 0) : ℕ)) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf S)).hom.app Z := by sorry
