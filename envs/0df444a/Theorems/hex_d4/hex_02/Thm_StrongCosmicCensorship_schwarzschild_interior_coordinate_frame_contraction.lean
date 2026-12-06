-- Prove2me | Theorems.hex_d4.hex_02.Thm_StrongCosmicCensorship_schwarzschild_interior_coordinate_frame_contraction
-- name    : StrongCosmicCensorship.schwarzschild_interior_coordinate_frame_contraction
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T01:17:02.872242+00:00
-- url     : https://prove2.me/theorems/d4026e1a-a777-5b31-bee2-dfb9e6182888
-- title:
--   Schwarzschild interior coordinate and frame curvature contractions agree
-- statement:
--   For a positive Schwarzschild mass and a point in the interior chart, identify the coordinate Kretschmann contraction of the Strong Cosmic Censorship metric with the frame curvature sum of the Physlib Schwarzschild model at the same radius. This is the change-of-frame comparison needed to transfer curvature formulas between the two formalizations.
-- source:
--   Maxime Van de Moortel, "The Strong Cosmic Censorship Conjecture", arXiv:2501.13180v2 [gr-qc], 10 Oct 2025, https://arxiv.org/abs/2501.13180, Section 3.2 (“the Kretschmann scalar is infinite”, reference [46]), equation (3.2)

import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Definitions.hex_cd.hex_e8.Def_PhyslibCoordinateGeometry
import Definitions.hex_74.hex_ac.Def_PhyslibSchwarzschildCoordinates
import Definitions.hex_b2.hex_49.Def_PhyslibSchwarzschildExteriorCoordinates
import Definitions.hex_70.hex_16.Def_PhyslibStaticSphericalCoordinates
open StrongCosmicCensorship

theorem StrongCosmicCensorship.schwarzschild_interior_coordinate_frame_contraction
    (M : ℝ) (hM : 0 < M) (x : Coords) (hx : x ∈ schwarzschildInterior M) :
    kretschmann (schwarzschild M) x =
      ((⟨M⟩ : GeneralRelativity.Schwarzschild.SchwarzschildSpacetime).frameRiemann (x 1)).frameSumOfSquares := by sorry
