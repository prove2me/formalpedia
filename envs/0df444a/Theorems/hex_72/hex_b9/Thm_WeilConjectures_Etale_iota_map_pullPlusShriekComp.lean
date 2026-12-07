-- Prove2me | Theorems.hex_72.hex_b9.Thm_WeilConjectures_Etale_iota_map_pullPlusShriekComp
-- name    : WeilConjectures.Etale.iota_map_pullPlusShriekComp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:27:06.766341+00:00
-- url     : https://prove2.me/theorems/72b9e60d-6c22-5a1f-a872-f76cfca46016
-- title:
--   The composition isomorphism of extensions by zero on $D^+$ and on $D$
-- statement:
--   For open immersions $j$, $k$ and $M\in D^+$, the isomorphism $(kj)_!^+\cong k_!^+j_!^+$ at $M$, viewed in $D$, is the derived isomorphism induced by $(kj)_!\cong k_!j_!$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3a.hex_7d.Def_WeilConjectures_Etale_PullPlusShriekCompIdLeftDefs

attribute [local instance] WeilConjectures.Etale.sq1dShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

theorem WeilConjectures.Etale.iota_map_pullPlusShriekComp {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (k : P ⟶ Y) [IsOpenImmersion k] (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    DerivedCategory.Plus.ι.map ((pPSC j k).hom.app M) =
      (derivedNatIso (shriekCompIso j k)).hom.app (DerivedCategory.Plus.ι.obj M) ≫
        (derivedCompIso (shriek j) (shriek k)).inv.app (DerivedCategory.Plus.ι.obj M) := by sorry
