-- Prove2me | Theorems.hex_6a.hex_e1.Thm_WeilConjectures_PoincareDuality_TraceFK_chartH2mu_transfer_degree
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartH2mu_transfer_degree
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:31.668808+00:00
-- url     : https://prove2.me/theorems/6ae1c0ae-9a9a-5cfe-aefa-c68949101eb4
-- title:
--   The trace of curves is compatible with transfer on μ_n
-- statement:
--   For a finite flat map of smooth proper curves $f:X\to Y$ over $k$ and $n$ invertible, the transfer $H^2(X,\mu_n)\to H^2(Y,\mu_n)$ is compatible with the identifications $H^2(-,\mu_n)\cong\mathbb Z/n$.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.3 and the diagram before it, p. 136 (PDF p. 152): the norm on the Kummer sequence, and cl(N(L)) = S(cl(L)) for a finite flat morphism. Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, construction of the trace for curves, pp. 136–137 (PDF pp. 152–153): H²(X, μ_n) ≅ ℤ/n through the Kummer sequence, and for a non-complete curve through its smooth compactification. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_e4.hex_d4.Def_WeilConjectures_Etale_TraceFlatClopenRankHeavy
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
import Theorems.hex_af.hex_23.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuFlat_isIso
import Mathlib
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [Flat f] [IsDominant f] [IsLocallyNoetherian Y]
  (cX : X ⟶ Spec (.of k)) [IsProper cX] [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)
variable [LocallyOfFinitePresentation f]
set_option backward.isDefEq.respectTransparency.types false
include hf

theorem WeilConjectures.PoincareDuality.TraceFK.chartH2mu_transfer_degree (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (z : (mu X n).H 2) :
    let m := flat f (betaMu f n)
    let : IsIso m := chartMuFlat_isIso f cY n hζ
    HigherDirectImage.Curve.H2muEquivZMod cY n hn
      (Sheaf.H.map ((finiteFlatTrace f).hom.app (mu Y n)) 2
        (Sheaf.H.map ((smallEtalePushforward f).map (inv m)) 2
          ((HFiniteEquiv f (mu X n) 2).symm z))) =
      HigherDirectImage.Curve.H2muEquivZMod cX n hn z := by sorry
