-- Prove2me | Theorems.hex_d8.hex_a8.Thm_Eden_dimH_attractor_lt_globalLyapunovDimension
-- name    : Eden.dimH_attractor_lt_globalLyapunovDimension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:53:29.784513+00:00
-- url     : https://prove2.me/theorems/d8a858a2-f555-4672-826b-626a773ec583
-- title:
--   Eden: dim H attractor lt global Lyapunov Dimension
-- statement:
--   The geometric dimension of A is strictly below its global Lyapunov dimension.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/TorusDirections.lean#L81-L85
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/TorusDirections.lean#L81-L85

import Definitions.hex_72.hex_51.Def_Eden_StationaryFactors
import Definitions.hex_13.hex_02.Def_Eden_ExponentSums
import Definitions.hex_b5.hex_69.Def_Eden_HausdorffDimensions
import Definitions.hex_7d.hex_ee.Def_Eden_TorusDirections
set_option autoImplicit true
noncomputable section
open Set Filter Topology MeasureTheory
open Eden

theorem Eden.dimH_attractor_lt_globalLyapunovDimension {c : ℝ} (hc : 4 < c) :
    (dimH attractor).toReal < globalLyapunovDimension c attractor := by sorry
