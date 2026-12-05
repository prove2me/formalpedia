-- Prove2me | Theorems.hex_b5.hex_31.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTraceConst_openFiniteModel_baseChange
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfTraceConst_openFiniteModel_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:15:26.588628+00:00
-- url     : https://prove2.me/theorems/b53120cb-1843-5d70-b29f-0e185eee72f8
-- title:
--   The quasi-finite trace on constants commutes with base change
-- statement:
--   The trace on constant sheaves of a finite model commutes with base change in a cartesian situation.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Mathlib
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
local notation "PB" => smallEtalePullback
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.qfTraceConst_openFiniteModel_baseChange {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
    {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')] (A : Ab.{1}) :
    (PB v).map ((qfTraceConst (openFiniteModel j p)).app A) ≫ (constIso v A).hom =
      higherDirectImageBaseChange hP 0 ((shriek j).obj (const U A)) ≫
        (higherDirectImage p' 0).map
          ((shriekCartesianIso j i u j' hJ).hom.app (const U A) ≫
            (shriek j').map (constIso u A).hom) ≫
        (qfTraceConst (openFiniteModel j' p')).app A := by sorry
