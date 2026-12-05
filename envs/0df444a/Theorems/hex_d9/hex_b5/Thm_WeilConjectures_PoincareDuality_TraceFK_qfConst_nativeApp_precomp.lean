-- Prove2me | Theorems.hex_d9.hex_b5.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_nativeApp_precomp
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_precomp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:31.449573+00:00
-- url     : https://prove2.me/theorems/d9b5e9f6-6ff9-5254-9a99-ed17a4ff5266
-- title:
--   Reading of the constant trace under a precomposition
-- statement:
--   For a finite model $(j,p)$ — an open immersion $j:U\to P$ followed by a finite morphism $p:P\to Y$ with $j\circ p$ flat and locally of finite presentation — an abelian group $A$ and any morphism $a:X\to p_*j_!A_U$ of sheaves on $Y$, $a$ followed by the constant trace equals $a$ followed by the comparison $(j\circ p)^*A_Y\cong A_U$ and the trace of the model at $A_Y$.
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

theorem WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_precomp
    {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (A : Ab.{1})
    {X : SmallEtaleAbelianSheaf Y}
    (a : X ⟶ (higherDirectImage p 0).obj ((shriek j).obj (const U A))) :
    a ≫ (qfTraceConst (openFiniteModel j p)).app A =
      a ≫ (higherDirectImage p 0).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
        (qfTrace (openFiniteModel j p)).app (const Y A) := by sorry
