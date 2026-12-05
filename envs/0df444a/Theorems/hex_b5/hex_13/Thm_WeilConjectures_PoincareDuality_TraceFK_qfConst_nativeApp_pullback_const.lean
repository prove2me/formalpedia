-- Prove2me | Theorems.hex_b5.hex_13.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_nativeApp_pullback_const
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_pullback_const
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:20.18353+00:00
-- url     : https://prove2.me/theorems/b51363fb-9f57-57eb-b71b-877e0456340e
-- title:
--   Pulled-back reading of the constant trace, with the output coefficient
-- statement:
--   For a finite model $(j,p)$ — an open immersion $j:U\to P$ followed by a finite morphism $p:P\to Y$ with $j\circ p$ flat and locally of finite presentation — a morphism $v:T\to Y$ and an abelian group $A$, the identity of the constant trace with the comparison followed by the trace remains true after applying $v^*$ and composing with $v^*A_Y\cong A_T$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The quasi-finite trace on constants commutes with base change”, which follows Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Mathlib
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_pullback_const
    {U P Y T : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (v : T ⟶ Y) (A : Ab.{1}) :
    (smallEtalePullback v).map ((qfTraceConst (openFiniteModel j p)).app A) ≫
        (constIso v A).hom =
      (smallEtalePullback v).map
        ((higherDirectImage p 0).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
          (qfTrace (openFiniteModel j p)).app (const Y A)) ≫ (constIso v A).hom := by sorry
