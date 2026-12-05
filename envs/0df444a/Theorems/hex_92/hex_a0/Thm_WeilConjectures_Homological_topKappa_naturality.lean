-- Prove2me | Theorems.hex_92.hex_a0.Thm_WeilConjectures_Homological_topKappa_naturality
-- name    : WeilConjectures.Homological.topKappa_naturality
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:26:47.024585+00:00
-- url     : https://prove2.me/theorems/92a0554b-d7f4-5c1e-b489-28ab35dbfc10
-- title:
--   Naturality of the top truncation across diagrams
-- statement:
--   For diagrams $L$, $L'$ concentrated in degrees $\le e$ and $f:L_x\to L'_{x'}$, $\kappa_x$ followed by $H^e(f)[-e]$ equals $f$ followed by $\kappa_{x'}$.
--   For a diagram $L$ in $D^+(\mathcal A)$ concentrated in degrees $\le e$, $\kappa_x:L_x\to H^e(L_x)[-e]$ is the truncation $L_x\to\tau_{\ge e}L_x$ followed by `topTruncationNatIso`.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Remark 13.12.4 (tag 08J5), p. 42 (canonical truncation triangle). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncationNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.PoincareDuality.TraceFK (topTruncationNatIso isIso_topEdge_truncation)
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
variable {D : Type*} [Category* D]

theorem WeilConjectures.Homological.topKappa_naturality {D' : Type*} [Category* D'] (L : D ⥤ DerivedCategory.Plus A)
    (L' : D' ⥤ DerivedCategory.Plus A) (e : ℤ) [∀ x, (L.obj x).IsLE e] [∀ x, (L'.obj x).IsLE e]
    (x : D) (x' : D') (f : L.obj x ⟶ L'.obj x') :
    ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app (L.obj x) ≫ (topTruncationNatIso L e).hom.app x) ≫
        (DerivedCategory.Plus.singleFunctor A e).map ((DerivedCategory.Plus.homologyFunctor A e).map f) =
      f ≫ (DerivedCategory.Plus.TStructure.t.truncGEπ e).app (L'.obj x') ≫
        (topTruncationNatIso L' e).hom.app x' := by sorry
