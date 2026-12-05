-- Prove2me | Theorems.hex_c9.hex_0d.Thm_WeilConjectures_Etale_sq10Exchange_chartCoeff_supportedTrace
-- name    : WeilConjectures.Etale.sq10Exchange_chartCoeff_supportedTrace
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:26.552001+00:00
-- url     : https://prove2.me/theorems/c90dfc0d-9dd9-53c6-97cd-549d44617af3
-- title:
--   Degree-zero trace and supported trace of a global finite model
-- statement:
--   Let $i:U\to M$, $t:M\to P$, $k:Y\to Q$ be open immersions, $r:M\to Y$, $p:P\to Q$ finite with $(t,r,p,k)$ cartesian, $ir$ and $pti$ flat of finite presentation, and $B$ an abelian group. Then the exchange $k_!r_*i_!B_U\cong p_*(ti)_!(\dots)$ (`sq10Exchange`), followed by $p_*(ti)_!$ of the chart coefficients and the supported trace of $(ti,p)$ on $k_!B_Y$, equals $k_!$ of the degree-zero trace of the open-in-finite model $(i,r)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3 (Var 2, Var 4), pp. 263–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Definitions.hex_8a.hex_c2.Def_WeilConjectures_Etale_Sq10Restrict
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.TraceFlat (supportedTrace)
open WeilConjectures.CurveTrace.Nonreduced (chartCoeff)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.sq10Exchange_chartCoeff_supportedTrace {U M P Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (r : M ⟶ Y) [IsFinite r] (p : P ⟶ Q) [IsFinite p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t r p k)
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)]
    [Flat ((i ≫ t) ≫ p)] [LocallyOfFinitePresentation ((i ≫ t) ≫ p)]
    (h : (i ≫ t) ≫ p = (i ≫ r) ≫ k) (B : Ab.{1}) :
    (sq10Exchange i t r p k H).app (const U B) ≫
        (smallEtalePushforward p).map ((shriek (i ≫ t)).map (chartCoeff (i ≫ r) k (i ≫ t) p h B)) ≫
        (supportedTrace (i ≫ t) p).app ((shriek k).obj (const Y B)) =
      (shriek k).map ((qfTraceConst (openFiniteModel i r)).app B) := by sorry
