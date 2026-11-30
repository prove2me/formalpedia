-- Prove2me | Theorems.hex_c6.hex_75.Thm_PositivityTheory_RgJS_HomogeneousSumBound_summable_poly_geom
-- name    : PositivityTheory.RgJS.HomogeneousSumBound.summable_poly_geom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:34:07.333732+00:00
-- url     : https://prove2.me/theorems/c675dea3-d723-5e72-9998-37d210939ddb
-- title:
--   Homogeneous Sum Bound: summable poly geom
-- statement:
--   The Homogeneous Sum Bound construction uses the summable poly geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PolynomialGeometricSums/HomogeneousSumBound.lean#L85-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PolynomialGeometricSums/HomogeneousSumBound.lean#L85-L107

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d2.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PolynomialGeometricSums_HomogeneousSumBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.HomogeneousSumBound

theorem PositivityTheory.RgJS.HomogeneousSumBound.summable_poly_geom (c N : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun k : ℕ => ((k + c + 1 : ℕ) : ℝ) ^ N * r ^ k := by sorry
