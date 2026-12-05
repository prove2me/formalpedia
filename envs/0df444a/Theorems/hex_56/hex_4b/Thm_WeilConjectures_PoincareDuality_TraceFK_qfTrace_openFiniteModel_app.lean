-- Prove2me | Theorems.hex_56.hex_4b.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTrace_openFiniteModel_app
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfTrace_openFiniteModel_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:58.565146+00:00
-- url     : https://prove2.me/theorems/564bc8c8-f586-5fd3-a808-618f3537eff1
-- title:
--   The trace of a finite model read through the ordinary pushforward
-- statement:
--   For a finite model $(j,p)$ — an open immersion $j:U\to P$ followed by a finite morphism $p:P\to Y$ with $j\circ p$ flat and locally of finite presentation — and an abelian sheaf $F$ on $Y_{\text{ét}}$, the trace of the finite model at $F$ equals the comparison $R^0p_*\cong p_*$ at $j_!(j\circ p)^*F$ followed by the trace with supports $p_*j_!(j\circ p)^*F\to F$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The finite trace with supports commutes with base change”; no specific literature source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_83.hex_32.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceHeavy
import Mathlib
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
local notation "PB" => smallEtalePullback
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.qfTrace_openFiniteModel_app {U P Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (F : SmallEtaleAbelianSheaf Y) :
    (qfTrace (openFiniteModel j p)).app F =
      (higherDirectImageZeroIso p).hom.app ((PB (j ≫ p) ⋙ shriek j).obj F) ≫
        (supportedTrace j p).app F := by sorry
