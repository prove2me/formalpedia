-- Prove2me | Theorems.hex_4f.hex_cb.Thm_GlobalTheory_T_mul_smallBounds_le_roundedSizeBound
-- name    : GlobalTheory.T.mul_smallBounds_le_roundedSizeBound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:20:51.189209+00:00
-- url     : https://prove2.me/theorems/4fcb736a-5aeb-546c-8d63-67e61696d4e4
-- title:
--   T: mul small Bounds le rounded Size Bound
-- statement:
--   The T construction uses the mul small Bounds le rounded Size Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MulSmallBoundsLeParametersRoundedSizeBoundStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MulSmallBoundsLeParametersRoundedSizeBoundStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSmallBoundsLeRoundedSizeBound
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_a7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSmallBoundsLeParametersRoundedSizeBoundStatement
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

theorem GlobalTheory.T.mul_smallBounds_le_roundedSizeBound : ∀ {D : D7} (L : SizeData₂ D) (C C' : ℝ) (j : ℕ), Roomy L C' → 0 ≤ C → 2 * C ≤ C' → 2 * j + 2 ≤ D.host.Lw → C * ((j : ℝ) + 1) * (((wHat D + sHat L + etaHat L : ℕ) : ℝ) + 1) ≤ (bHat L : ℝ) := by sorry
