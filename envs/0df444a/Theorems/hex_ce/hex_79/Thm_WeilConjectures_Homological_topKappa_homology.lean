-- Prove2me | Theorems.hex_ce.hex_79.Thm_WeilConjectures_Homological_topKappa_homology
-- name    : WeilConjectures.Homological.topKappa_homology
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:26:47.110377+00:00
-- url     : https://prove2.me/theorems/ce799c90-273f-50dd-9198-25cbf8763a87
-- title:
--   The top truncation induces the identity on $H^e$
-- statement:
--   For a diagram $L$ concentrated in degrees $\le e$, $H^e(\kappa_x)$ followed by $H^e(M[-e])\cong M$ is the identity.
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
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
open WeilConjectures.PoincareDuality.TraceFK (topTruncationNatIso isIso_topEdge_truncation)
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
variable {D : Type*} [Category* D]

theorem WeilConjectures.Homological.topKappa_homology (L : D ⥤ DerivedCategory.Plus A) (e : ℤ) [∀ x, (L.obj x).IsLE e] (x : D) :
    (DerivedCategory.Plus.homologyFunctor A e).map
        ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app (L.obj x) ≫
          (topTruncationNatIso L e).hom.app x) ≫
      (sH e : _ ≅ 𝟭 A).hom.app ((DerivedCategory.Plus.homologyFunctor A e).obj (L.obj x)) = 𝟙 _ := by sorry
