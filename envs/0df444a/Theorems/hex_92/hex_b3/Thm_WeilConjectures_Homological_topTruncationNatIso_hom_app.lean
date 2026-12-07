-- Prove2me | Theorems.hex_92.hex_b3.Thm_WeilConjectures_Homological_topTruncationNatIso_hom_app
-- name    : WeilConjectures.Homological.topTruncationNatIso_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:36.591898+00:00
-- url     : https://prove2.me/theorems/92b37deb-f14b-5499-b7ca-01657290e397
-- title:
--   Components of the top truncation identification
-- statement:
--   For a diagram $L$ concentrated in degrees $\le e$, the component at $x$ of $\tau_{\ge e}L_x\cong H^e(L_x)[-e]$ (`topTruncationNatIso`) is the identification of $\tau_{\ge e}L_x$ with $H^e(\tau_{\ge e}L_x)[-e]$ followed by the inverse of $H^e$ of the truncation, placed in degree $e$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Remark 13.12.4 (tag 08J5), p. 42 (canonical truncation triangle). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_95.hex_f7.Thm_WeilConjectures_Homological_isIso_homology_truncGEpi
import Mathlib
import Definitions.hex_98.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncationNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open private WeilConjectures.PoincareDuality.TraceFK.concentratedIso from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
open WeilConjectures.PoincareDuality.TraceFK (topTruncationNatIso)
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
local notation "cI" => WeilConjectures.PoincareDuality.TraceFK.concentratedIso
variable {D : Type*} [Category* D]

theorem WeilConjectures.Homological.topTruncationNatIso_hom_app (L : D ⥤ DerivedCategory.Plus A) (e : ℤ)
    [∀ x, (L.obj x).IsLE e] (x : D) :
    have := isIso_homology_truncGEpi (L.obj x) e
    (topTruncationNatIso L e).hom.app x =
      (cI ((DerivedCategory.Plus.TStructure.t.truncGE e).obj (L.obj x)) e).hom ≫
        (DerivedCategory.Plus.singleFunctor A e).map
          (inv ((DerivedCategory.Plus.homologyFunctor A e).map
            ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app (L.obj x)))) := by sorry
