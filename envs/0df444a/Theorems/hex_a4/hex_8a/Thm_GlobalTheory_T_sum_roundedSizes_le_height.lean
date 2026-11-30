-- Prove2me | Theorems.hex_a4.hex_8a.Thm_GlobalTheory_T_sum_roundedSizes_le_height
-- name    : GlobalTheory.T.sum_roundedSizes_le_height
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:21:12.904877+00:00
-- url     : https://prove2.me/theorems/a48a439a-2fa3-4c99-9f5d-316b3baea3e8
-- title:
--   T: sum rounded Sizes le height
-- statement:
--   The T construction uses the sum rounded Sizes le height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RoundedSizesSumLeParametersPageHeightStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RoundedSizesSumLeParametersPageHeightStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizesSumLePageHeight
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_bc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizesSumLeParametersPageHeightStatement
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

theorem GlobalTheory.T.sum_roundedSizes_le_height : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ), Roomy L C → (bHat L : ℝ) + (etaHat L : ℝ) + (sHat L : ℝ) ≤ hPage L := by sorry
