-- Prove2me | Theorems.hex_9a.hex_6f.Thm_WeilConjectures_PoincareDuality_TraceFK_refinementRelativePushMap_coordinate
-- name    : WeilConjectures.PoincareDuality.TraceFK.refinementRelativePushMap_coordinate
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:05:43.977939+00:00
-- url     : https://prove2.me/theorems/9a6ff15d-87e4-5203-b45a-c38226c7a29c
-- title:
--   The refinement comparison in coordinates
-- statement:
--   Here $j:U\to P$, $j':U\to Q$ are open immersions and $r:P\to Q$ a refinement with $j'=j\circ r$ (pullback square), over $p:Q\to Y$. On stalks at a geometric point, the refinement comparison maps the coordinate at a point of the fibre to the coordinate at its image.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_19.hex_97.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativePush

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
local notation "PB" => smallEtalePullback
variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (F : SmallEtaleAbelianSheaf Y)
local notation "G" => (Functor.obj (PB (j ≫ (r ≫ p)) ⋙ shriek j) F)
local notation "G₀" => (Functor.obj (PB (j' ≫ p) ⋙ shriek j') F)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.refinementRelativePushMap_coordinate {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (t : FibPt (r ≫ p) s) :
    let u : FibPt p s := ⟨t.val ≫ r, (Category.assoc _ _ _).trans t.property⟩
    (Scheme.pointSmallEtale s).sheafFiber.map (refinementRelativePushMap j j' h p F) ≫
      stalkMap (r ≫ p) s G t =
    stalkMap p s G₀ u ≫ (sheafFiberPullbackIso r t.val).hom.app G₀ ≫
      (Scheme.pointSmallEtale t.val).sheafFiber.map (refinementRelativePullMap j j' h p F) := by sorry
