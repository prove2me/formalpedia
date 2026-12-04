-- Prove2me | Theorems.hex_7c.hex_22.Thm_GlobalTheory_T_twistedDualPageWord_clusterDepth_long_orbit
-- name    : GlobalTheory.T.twistedDualPageWord_clusterDepth_long_orbit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:55:04.788286+00:00
-- url     : https://prove2.me/theorems/7c22e719-0b4c-5c96-8b3e-e7d9cfece322
-- title:
--   T: twisted Dual Page Word cluster Depth long orbit
-- statement:
--   The T construction uses the twisted Dual Page Word cluster Depth long orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordClusterDepthLongOrbitStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordClusterDepthLongOrbitStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordClusterDepthLongOrbit
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_ac.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordClusterDepthLongOrbitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedDualPageWord_clusterDepth_long_orbit : ∀ {D : D7} (L : SizeData₂ D) (_ : ParameterChoice' D L) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG) (l : ℕ), Roomy L C → 11 ≤ l → (l : ℝ) < LevelStarExponents.lA L → 4 * D.host.Lw < orderOf φ.2 → (pageWord L j ε τ φ).HypA (depth L l) := by sorry
