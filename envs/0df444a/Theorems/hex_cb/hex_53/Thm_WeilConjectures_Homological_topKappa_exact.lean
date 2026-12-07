-- Prove2me | Theorems.hex_cb.hex_53.Thm_WeilConjectures_Homological_topKappa_exact
-- name    : WeilConjectures.Homological.topKappa_exact
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:16.175207+00:00
-- url     : https://prove2.me/theorems/cb538b98-e313-5179-9c7d-9b783669098b
-- title:
--   The top truncation commutes with an exact functor
-- statement:
--   For an exact $\varphi$ and a diagram $L$ concentrated in degrees $\le e$ (also after $\varphi^+$), $\varphi^+(\kappa_x)$ followed by $\varphi^+(H^e(L_x)[-e])\cong(\varphi H^eL_x)[-e]$ and $(H^e\varphi^+\cong\varphi H^e)^{-1}[-e]$ equals $\kappa$ for $\varphi^+L$ at $x$.
--   For a diagram $L$ in $D^+(\mathcal A)$ concentrated in degrees $\le e$, $\kappa_x:L_x\to H^e(L_x)[-e]$ is the truncation $L_x\to\tau_{\ge e}L_x$ followed by `topTruncationNatIso`.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Remark 13.12.4 (tag 08J5), p. 42 (canonical truncation triangle); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.7, p. 357; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_98.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncationNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso topTruncationNatIso)
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
variable {D : Type*} [Category* D]

theorem WeilConjectures.Homological.topKappa_exact (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]
    (L : D ⥤ DerivedCategory.Plus A) (e : ℤ) [∀ x, (L.obj x).IsLE e]
    [∀ x, ((L ⋙ pullPlus φ).obj x).IsLE e] (x : D) :
    (pullPlus φ).map ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app (L.obj x) ≫
          (topTruncationNatIso L e).hom.app x) ≫
        (exactPlusSingleNatIso φ e).hom.app
          ((DerivedCategory.Plus.homologyFunctor A e).obj (L.obj x)) ≫
        (DerivedCategory.Plus.singleFunctor B e).map ((exactPlusHomologyNatIso φ e).inv.app (L.obj x)) =
      (DerivedCategory.Plus.TStructure.t.truncGEπ e).app ((L ⋙ pullPlus φ).obj x) ≫
        (topTruncationNatIso (L ⋙ pullPlus φ) e).hom.app x := by sorry
