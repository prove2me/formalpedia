-- Prove2me | Theorems.hex_63.hex_29.Thm_WeilConjectures_Etale_openCounit_single
-- name    : WeilConjectures.Etale.openCounit_single
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T11:32:18.550494+00:00
-- url     : https://prove2.me/theorems/63290bd2-a9ae-5638-a6c2-9994444d8dbc
-- title:
--   The counit of $k_!\dashv k^*$ on a sheaf placed in degree zero
-- statement:
--   For an open immersion $k:Y\to Q$ and a sheaf $Z$ on $Q$, the counit of the derived adjunction $k_!\dashv k^*$ at $Z[0]$ is $k_!(k^*Z[0])\cong k_!((k^*Z)[0])\cong(k_!k^*Z)[0]$ followed by the counit of $k_!\dashv k^*$ in degree $0$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.1, p. 213. Compatibility of derived functors of exact functors with single complexes. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_36.hex_31.Def_WeilConjectures_Etale_OpenExchangeDegreeZeroCoreDiagramDefs

attribute [local instance] WeilConjectures.Etale.gsqShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.openCounit_single {Y Q : Scheme.{0}} (k : Y ⟶ Q) [IsOpenImmersion k] (Z : SmallEtaleAbelianSheaf Q) :
    (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction k).counit.app ((Sp _ 0).obj Z) =
      (pullPlus (shriek k)).map ((exactPlusSingleNatIso (restr k) 0).hom.app Z) ≫
        (exactPlusSingleNatIso (shriek k) 0).hom.app ((restr k).obj Z) ≫
        (Sp _ 0).map ((shriekAdj k).counit.app Z) := by sorry
