-- Prove2me | Theorems.hex_b3.hex_f7.Thm_Cosmology_FLRW_einsteinTensor_ofCosmology_iff_friedmann
-- name    : Cosmology.FLRW.einsteinTensor_ofCosmology_iff_friedmann
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T04:37:26.700141+00:00
-- url     : https://prove2.me/theorems/b3f7bfce-8acf-4845-8433-b75f84cf50fc
-- title:
--   FLRW Einstein equations are equivalent to the Friedmann equations
-- statement:
--   At a regular spatial chart point with coordinate time τ = c t, the comoving-fluid Einstein equations hold exactly when both physical-time Friedmann equations hold. The source proof is by Alex Vergara Gil.
-- source:
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Cosmology/FLRW/FriedmannEquations.lean#L341-L386

import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Definitions.hex_cd.hex_e8.Def_PhyslibCoordinateGeometry
import Definitions.hex_73.hex_99.Def_PhyslibFLRWCoordinates
import Definitions.hex_da.hex_83.Def_PhyslibPhysicalCosmology

open GeneralRelativity GeneralRelativity.CoordinateCurvature Cosmology Cosmology.FLRW

theorem Cosmology.FLRW.einsteinTensor_ofCosmology_iff_friedmann (c : SpeedOfLight) (U : Cosmology.FLRW)
    (F : Cosmology.CosmicFluid) (Λ : ℝ) (G : GravitationalConstant) {t : Time} (ht : t ∈ U.I)
    (x : Fin 4 → ℝ) (hx0 : x 0 = (c : ℝ) * t.val) (hr : x 1 ≠ 0)
    (hkr : 1 - U.geometry.curvature * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    (∀ i j, (FLRWSpacetime.ofCosmology c U).toCoordinateMetric.einsteinTensor x i j
          + Λ * (FLRWSpacetime.ofCosmology c U).metric x i j
        = 8 * Real.pi * G.val / (c : ℝ) ^ 4 * GeneralRelativity.perfectFluidStressEnergy c (F.ρ t) (F.p t)
            ((FLRWSpacetime.ofCosmology c U).metric x) i j)
      ↔ Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann U.a F.ρ U.geometry.curvature Λ
            G.val c t
          ∧ Cosmology.FLRW.FriedmannEquation.SecondOrderFriedmann U.a F.ρ F.p Λ G.val c t := by sorry
