-- Prove2me | Theorems.hex_95.hex_7c.Thm_WeilConjectures_PoincareDuality_TraceFK_openFiniteConstTrace_eq
-- name    : WeilConjectures.PoincareDuality.TraceFK.openFiniteConstTrace_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:04:46.677686+00:00
-- url     : https://prove2.me/theorems/957cce53-b3bc-52a0-bcbf-31e567bb7721
-- title:
--   Unfolding of the finite constant trace
-- statement:
--   For a finite model $(j,p)$ — an open immersion $j:U\to P$ followed by a finite morphism $p:P\to Y$ with $j\circ p$ flat and locally of finite presentation — and an abelian group $A$, the finite constant trace $p_*j_!A_U\to A_Y$ is, by definition, $p_*j_!$ of the inverse comparison $(j\circ p)^*A_Y\cong A_U$ followed by the trace with supports at $A_Y$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The finite trace with supports commutes with base change”; no specific literature source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_a4.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

theorem WeilConjectures.PoincareDuality.TraceFK.openFiniteConstTrace_eq {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (A : Ab.{1}) :
    openFiniteConstTrace j p A =
      (smallEtalePushforward p).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
        (supportedTrace j p).app (const Y A) := by sorry
