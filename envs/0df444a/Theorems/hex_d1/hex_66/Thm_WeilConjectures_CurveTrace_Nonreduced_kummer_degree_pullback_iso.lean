-- Prove2me | Theorems.hex_d1.hex_66.Thm_WeilConjectures_CurveTrace_Nonreduced_kummer_degree_pullback_iso
-- name    : WeilConjectures.CurveTrace.Nonreduced.kummer_degree_pullback_iso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:37.992857+00:00
-- url     : https://prove2.me/theorems/d166f3fd-f2c4-5730-8651-b03826510983
-- title:
--   The degree $H^2(\mu_n)\cong\mathbb Z/n$ is invariant under isomorphisms of proper smooth curves
-- statement:
--   Let $k$ be algebraically closed, $X,Y$ integral, proper and smooth of relative dimension $1$ over $k$, $f:X\cong Y$ over $k$, $n\ge1$ invertible. For $z\in H^2(Y,\mu_n)$, $\deg_X(f^*z)=\deg_Y(z)$, where $f^*$ is the pullback on $\mu_n$-cohomology (`pullbackCoeff f (betaMu f n)`) and $\deg$ the Kummer degree isomorphism (`H2muEquivZMod`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. IX, Corollary 4.7, p. 24; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.5, p. 307. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
import Mathlib
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Curve (H2muEquivZMod)

theorem WeilConjectures.CurveTrace.Nonreduced.kummer_degree_pullback_iso
    {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsIso f] (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k))
    [IsProper cX] [IsProper cY] [SmoothOfRelativeDimension 1 cX]
    [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (z : (mu Y n).H 2) :
    H2muEquivZMod cX n hn (pullbackCoeff f (betaMu f n) 2 z) = H2muEquivZMod cY n hn z := by sorry
