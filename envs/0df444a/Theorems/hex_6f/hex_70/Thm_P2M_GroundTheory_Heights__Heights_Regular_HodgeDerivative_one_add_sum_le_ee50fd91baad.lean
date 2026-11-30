-- Prove2me | Theorems.hex_6f.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_one_add_sum_le_ee50fd91baad
-- name    : P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_one_add_sum_le_ee50fd91baad
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T04:18:19.593021+00:00
-- url     : https://prove2.me/theorems/6f70b71e-05de-4908-a9db-d9a07b4caf2d
-- title:
--   P2 M Ground Theory Heights  Heights Regular Hodge Derivative one add sum le ee50fd91baad: P2 M Ground Theory Heights  Heights Regular Hodge Derivative one add sum le ee50fd91baad
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Hodge Derivative one add sum le ee50fd91baad construction uses the P2 M Ground Theory Heights  Heights Regular Hodge Derivative one add sum le ee50fd91baad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PHodgeDerivative.lean#L131-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PHodgeDerivative.lean#L131-L158

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_f6.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_StatementsBounds
import Definitions.hex_ec.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PChartBounds
import Definitions.hex_38.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PHodgeDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open Metric Filter Topology Matrix
open GroundTheory.Heights₂.Heights.MCBounds GroundTheory.Heights₂.Heights.MCDet
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.HodgeDerivative

theorem P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_one_add_sum_le_ee50fd91baad {n a : ℕ} (h : a ≤ n) {z : Fin n → ℂ}
    (hz : z ∈ puncturedChart h (ball (0 : Fin n → ℂ) 1)) :
    1 + ∑ i, ‖cuspCoord h z i‖⁻¹ ≤ (1 + a) * Real.exp (chartRadius h z / 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«HodgeDerivative».«one_add_sum_le» := P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_one_add_sum_le_ee50fd91baad
