-- Prove2me | Theorems.hex_a6.hex_d0.Thm_WeilConjectures_Etale_finiteFirst_levelDiagram
-- name    : WeilConjectures.Etale.finiteFirst_levelDiagram
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:00.498238+00:00
-- url     : https://prove2.me/theorems/a6d002c7-0fa2-5e80-aa9b-32c9421960de
-- title:
--   The degree-zero compactly supported images of the constant levels form a Leray level diagram
-- statement:
--   Let $i:U\to M$ be an open immersion and $r:M\to T$. The diagram $x\mapsto R^0(i,r)_!\Lambda_{U,x}$ placed in degree $0$ is a Leray level diagram.
--   A *Leray level diagram* (`LerayLevelDiagram E`) is a diagram $E$ in $D^+$ of abelian étale sheaves on $X$ each of whose values is isomorphic to the image, under the forgetful functor, of a complex of sheaves of $\mathbb Z/n$-modules for some $n\ne0$.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.finiteFirst_levelDiagram (ℓ : ℕ) [Fact ℓ.Prime] {U M T : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ T) :
    LerayLevelDiagram ((CurveTr.Dsh ℓ U ⋙ RfShriek.higher i r (2 * 0)) ⋙ Sp (SmallEtaleAbelianSheaf T) 0) := by sorry
