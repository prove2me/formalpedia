-- Prove2me | Theorems.hex_c8.hex_38.Thm_GlobalTheory_T_scale_log_mul_le_size_ratio
-- name    : GlobalTheory.T.scale_log_mul_le_size_ratio
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:10:31.171341+00:00
-- url     : https://prove2.me/theorems/c8386184-913b-5fc6-94aa-74f5dfe1959f
-- title:
--   T: scale log mul le size ratio
-- statement:
--   The T construction uses the scale log mul le size ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ScaleLogMulLeSizeRatioStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ScaleLogMulLeSizeRatioStatement.lean#L8-L9

import Mathlib
import Definitions.hex_dc.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ScaleLogMulLeSizeRatio
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b5.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ScaleLogMulLeSizeRatioStatement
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

theorem GlobalTheory.T.scale_log_mul_le_size_ratio : ∀ eps C A : ℝ, 0 < eps → 0 ≤ C → 0 ≤ A → ∃ x0 : ℝ, ∀ s : Scale, s.eps = eps → x0 ≤ s.x → C * (A * Real.log s.x + 1) * s.b' ≤ s.b := by sorry
