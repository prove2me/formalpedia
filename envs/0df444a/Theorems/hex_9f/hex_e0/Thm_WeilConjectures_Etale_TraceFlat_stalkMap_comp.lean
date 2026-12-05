-- Prove2me | Theorems.hex_9f.hex_e0.Thm_WeilConjectures_Etale_TraceFlat_stalkMap_comp
-- name    : WeilConjectures.Etale.TraceFlat.stalkMap_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:11.002407+00:00
-- url     : https://prove2.me/theorems/9fe045b7-b4f2-53f7-b54b-c92dc8afe8f5
-- title:
--   Stalk components of pushforwards along a composite
-- statement:
--   For $f:X\to Y$, $g:Y\to Z$ (universe $0$), a geometric point $s$ of $Z$ with separably closed field and a fibre point $t$ of $g\circ f$: the component at $t$ of the stalk of $(g\circ f)_*G$ is the component at $f\circ t$ for $g$ followed by the component at $t$ for $f$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for the sheaves and maps named here; they are expanded in this text.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  {K : Type} [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ Z)
  (t : FibPt (f ≫ g) s)
set_option quotPrecheck false in
local notation "u" => (⟨t.val ≫ f, (Category.assoc _ _ _).trans t.property⟩ : FibPt g s)
set_option quotPrecheck false in
local notation "w" => (⟨t.val, rfl⟩ : FibPt f (t.val ≫ f))
local notation "PF" => smallEtalePushforward
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.stalkMap_comp (G : SmallEtaleAbelianSheaf X) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((smallEtalePushforwardComp f g).hom.app G) ≫
      stalkMap (f ≫ g) s G t =
    stalkMap g s ((PF f).obj G) u ≫ stalkMap f (t.val ≫ f) G w := by sorry
