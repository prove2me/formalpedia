-- Prove2me | Theorems.hex_5b.hex_21.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_transport_output
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfConst_transport_output
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:26.584287+00:00
-- url     : https://prove2.me/theorems/5b213ddc-bd8d-5f80-b21e-a54e54d87fd3
-- title:
--   The output coefficient isomorphism commutes with the trace of a finite model
-- statement:
--   For a finite model $(j,p)$ — an open immersion $j:U\to P$ followed by a finite morphism $p:P\to Y$ with $j\circ p$ flat and locally of finite presentation — a morphism $v:Y'\to Y$ (here $p:P\to Y'$) and an abelian group $A$: for any $l:X\to p_*j_!(j\circ p)^*v^*A_Y$, $l$ followed by the trace at $v^*A_Y$ and $v^*A_Y\cong A_{Y'}$ equals $l$ followed by the map induced by $v^*A_Y\cong A_{Y'}$ and the trace at $A_{Y'}$ (naturality of the trace).
-- source:
--   Auxiliary step, of this formalization, in the proof of “The quasi-finite trace on constants commutes with base change”, which follows Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_83.hex_32.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceHeavy
import Mathlib
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.qfConst_transport_output {U P Y Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y') [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (v : Y' ⟶ Y) (A : Ab.{1}) {X : SmallEtaleAbelianSheaf Y'}
    (l : X ⟶ (higherDirectImage p 0).obj
      ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj ((smallEtalePullback v).obj (const Y A))))) :
    (l ≫ (qfTrace (openFiniteModel j p)).app ((smallEtalePullback v).obj (const Y A))) ≫
      (constIso v A).hom =
    l ≫ (higherDirectImage p 0).map
      ((shriek j).map ((smallEtalePullback (j ≫ p)).map (constIso v A).hom)) ≫
      (qfTrace (openFiniteModel j p)).app (const Y' A) := by sorry
