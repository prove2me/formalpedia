-- Prove2me | Theorems.hex_69.hex_08.Thm_GeneralRelativity_Schwarzschild_SchwarzschildSpacetime_ricci_flat_and_kretschmann
-- name    : GeneralRelativity.Schwarzschild.SchwarzschildSpacetime.ricci_flat_and_kretschmann
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T03:07:16.406067+00:00
-- url     : https://prove2.me/theorems/6908bf63-e5b6-492c-90a7-e217313b9a73
-- title:
--   Schwarzschild exterior Ricci flatness and Kretschmann scalar
-- statement:
--   Let $S$ be a Schwarzschild spacetime of geometric mass $M$. Its coordinate Ricci tensor vanishes at every regular static-chart point. At every $r\ne0$, the frame contraction of its Riemann tensor gives the Kretschmann scalar $48M^2/r^6$. The two parts retain their respective hypotheses from the PhysLib formalization by Alex Vergara Gil.
-- source:
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/Schwarzschild/CoordinateCurvature.lean#L131-L142
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/Schwarzschild/ElectricWeyl.lean#L178-L183

import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Definitions.hex_cd.hex_e8.Def_PhyslibCoordinateGeometry
import Definitions.hex_74.hex_ac.Def_PhyslibSchwarzschildCoordinates
import Definitions.hex_b2.hex_49.Def_PhyslibSchwarzschildExteriorCoordinates
import Definitions.hex_70.hex_16.Def_PhyslibStaticSphericalCoordinates

open GeneralRelativity
open GeneralRelativity.Schwarzschild
open GeneralRelativity.Schwarzschild.SchwarzschildSpacetime

theorem GeneralRelativity.Schwarzschild.SchwarzschildSpacetime.ricci_flat_and_kretschmann (S : SchwarzschildSpacetime) :
    (∀ (p : S.toStaticSpherical.RegularPoint) (σ ν : Fin 4),
      S.toCoordinateMetric.ricciTensor p.x σ ν = 0) ∧
    (∀ (r : ℝ), r ≠ 0 → (S.frameRiemann r).frameSumOfSquares = 48 * S.M ^ 2 / r ^ 6) := by sorry
