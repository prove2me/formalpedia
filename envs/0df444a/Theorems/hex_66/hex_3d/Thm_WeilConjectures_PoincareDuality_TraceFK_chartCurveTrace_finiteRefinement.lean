-- Prove2me | Theorems.hex_66.hex_3d.Thm_WeilConjectures_PoincareDuality_TraceFK_chartCurveTrace_finiteRefinement
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_finiteRefinement
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:05:45.544319+00:00
-- url     : https://prove2.me/theorems/663d85c1-4121-5e6a-9256-b8fef14b7985
-- title:
--   The trace of curves along a finite refinement
-- statement:
--   For a finite refinement $r$ with $r\circ p$ finite flat dominant between smooth proper curves, the trace on $H^2(P,j_!\mathbb Z/n)$ agrees with that on $H^2(Q,j'_!\mathbb Z/n)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
import Definitions.hex_ea.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCurveHeavy
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
local notation "PB" => smallEtalePullback
variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) [IsFinite r] [IsFinite p]
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_finiteRefinement {k : Type} [Field k] [IsAlgClosed k]
    [IsIntegral P] [IsIntegral Y] [Flat (r ≫ p)]
    [LocallyOfFinitePresentation (r ≫ p)] [IsDominant (r ≫ p)] [IsLocallyNoetherian Y]
    [Flat (j' ≫ p)] [LocallyOfFinitePresentation (j' ≫ p)]
    (cP : P ⟶ Spec (.of k)) [IsProper cP] [SmoothOfRelativeDimension 1 cP]
    (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY]
    (hp : (r ≫ p) ≫ cY = cP) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (z : ((shriek j').obj (constZN U n)).H 2) :
    let A := ZN n
    let G₀ := (shriek j').obj ((PB (j' ≫ p)).obj (const Y A))
    let a₀ := (shriek j').map (constIso (j' ≫ p) A).inv
    let w := refinementRelativeLerayConst j j' h p A 2 z
    let ε := (shriek j).map ((constIso j A).inv ≫ (restrIsoPullback j).inv.app (const P A)) ≫
      (shriekAdj j).counit.app (const P A)
    HigherDirectImage.Curve.H2muEquivZMod cY n hn
      (Sheaf.H.map (phi cY n hζ) 2
        (Sheaf.H.map ((supportedTrace j' p).app (const Y A)) 2
          ((HFiniteEquiv p G₀ 2).symm (Sheaf.H.map a₀ 2 z)))) =
      HigherDirectImage.Curve.H2muEquivZMod cP n hn (Sheaf.H.map (phi cP n hζ) 2 (Sheaf.H.map ε 2 w)) := by sorry
