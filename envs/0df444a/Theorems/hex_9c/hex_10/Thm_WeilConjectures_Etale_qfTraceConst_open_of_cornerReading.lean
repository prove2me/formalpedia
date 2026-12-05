-- Prove2me | Theorems.hex_9c.hex_10.Thm_WeilConjectures_Etale_qfTraceConst_open_of_cornerReading
-- name    : WeilConjectures.Etale.qfTraceConst_open_of_cornerReading
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:12:52.66015+00:00
-- url     : https://prove2.me/theorems/9c100b73-3597-5bf8-b13f-d46a7316ca2d
-- title:
--   Degree-zero trace of a finite model along an open immersion, with the corner already read
-- statement:
--   Let $u:X\to T$ be flat of finite presentation with a model $a=(j,p)$, $p$ finite, $\iota:W\to X$ an open immersion and $a_W=(j\iota,p)$ the induced model of $u_W$. Let $\tau$ be a natural transformation equal to the degree-zero trace $\sigma_{a_W}$ (`qfTraceConst`), $\nu\in\mathbb N$, and $E$ the explicit map $R^0(j\iota,p)_!\Lambda_{W,\nu}\to R^0(j,p)_!R^0(\iota,1)_!\Lambda_{W,\nu}$ given by $p_*$ of $(j\iota)_!\cong j_!\iota_!$ followed by $R^0(j,p)_!$ of $\iota_!\cong R^0(\iota,1)_!$. Then $E$ followed by $R^0(a)_!(\kappa_\iota)$ (the counit `openCounitLevels`) and by $\sigma_a$ equals $\tau$ at level $\nu$.
--   $\Lambda_{X,\nu}$ denotes the constant étale sheaf $\mathbb Z/\ell^{\nu+1}$ on $X$ (`(CurveTr.Dsh ℓ X).obj ν`), the levels of the system $\nu\mapsto\Lambda_\nu$ with transition maps multiplication by $\ell$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3 (Var 3), pp. 263–264, 6.2.5, p. 265, and 6.2.11, p. 268. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.qfTraceConst_open_of_cornerReading (ℓ : ℕ) [Fact ℓ.Prime]
    {W X T : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι]
    {u : X ⟶ T} [Flat u] [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p]
    {uW : W ⟶ T} [Flat uW] [LocallyOfFinitePresentation uW] (pf : (ι ≫ a.j) ≫ a.p = uW)
    (τ : Const W ⋙ RfShriek.higher (ι ≫ a.j) a.p 0 ⟶ Const T)
    (hτ : τ = qfTraceConst ({ P := a.P, j := ι ≫ a.j, p := a.p, fac := pf } : Model uW)) (ν : ℕ)
    (E : (CurveTr.Dsh ℓ W ⋙ RfShriek.higher (ι ≫ a.j) a.p (2 * (0 + 0))).obj ν ⟶
      (CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0) ⋙ RfShriek.higher a.j a.p (2 * 0)).obj ν)
    (hE : E = (higherDirectImage a.p (2 * (0 + 0))).map ((shriekCompIso ι a.j).hom.app ((CurveTr.Dsh ℓ W).obj ν)) ≫
        (RfShriek.higher a.j a.p (2 * 0)).map
          (((higherDirectImageZeroIso (𝟙 X) ≪≫ smallEtalePushforwardId X).inv.app
                ((shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν)) :
              (shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν) ⟶
                (higherDirectImage (𝟙 X) 0).obj ((shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν))) :
            (shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν) ⟶
              (RfShriek.higher ι (𝟙 X) (2 * 0)).obj ((CurveTr.Dsh ℓ W).obj ν))) :
    E ≫ (RfShriek.higher a.j a.p (2 * 0)).map ((openCounitLevels ℓ ι).app ν) ≫
          ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
            (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) =
      (τ.app ((CurveTr.Lseq ℓ).obj ν) :
        (CurveTr.Dsh ℓ W ⋙ RfShriek.higher (ι ≫ a.j) a.p (2 * (0 + 0))).obj ν ⟶ _) := by sorry
