-- Prove2me | Theorems.hex_4b.hex_21.Thm_GlobalTheory_HTW_pageWord_hypA_depth_of_long_orbit
-- name    : GlobalTheory.HTW.pageWord_hypA_depth_of_long_orbit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:55:06.900278+00:00
-- url     : https://prove2.me/theorems/4b2199a5-90a5-5e3d-8531-68b68d4bccad
-- title:
--   HTW: page Word hyp A depth of long orbit
-- statement:
--   The HTW construction uses the page Word hyp A depth of long orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordClusterDepthLongOrbit.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordClusterDepthLongOrbit.lean#L14-L31

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordBoxStatement
import Definitions.hex_3b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersLeastPowerDepthSpecStatement
import Definitions.hex_78.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LongOrbitThickLettersClustersAndLengthStatement
import Definitions.hex_25.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordThickIffThickEmbeddingStatement
import Definitions.hex_a7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSmallBoundsLeParametersRoundedSizeBoundStatement
import Definitions.hex_2f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordClusterDepthLongOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW

theorem GlobalTheory.HTW.pageWord_hypA_depth_of_long_orbit {D : D7} (L : SizeData₂ D) (hP : ParameterChoice' D L) (C : ℝ)
    (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG) (l : ℕ) (hR : Roomy L C) (hl : 11 ≤ l)
    (hlA : (l : ℝ) < LevelStarExponents.lA L) (ho : 4 * D.host.Lw < orderOf φ.2) :
    (pageWord L j ε τ φ).HypA (depth L l) := by sorry
