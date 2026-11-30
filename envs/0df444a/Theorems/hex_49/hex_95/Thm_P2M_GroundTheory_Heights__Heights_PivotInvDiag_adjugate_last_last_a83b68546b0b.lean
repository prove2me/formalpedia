-- Prove2me | Theorems.hex_49.hex_95.Thm_P2M_GroundTheory_Heights__Heights_PivotInvDiag_adjugate_last_last_a83b68546b0b
-- name    : P2M_GroundTheory_Heights__Heights_PivotInvDiag_adjugate_last_last_a83b68546b0b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:26.98138+00:00
-- url     : https://prove2.me/theorems/4995b9dd-ec15-519d-81f6-938b39748753
-- title:
--   P2 M Ground Theory Heights  Heights Pivot Inv Diag adjugate last last a83b68546b0b: P2 M Ground Theory Heights  Heights Pivot Inv Diag adjugate last last a83b68546b0b
-- statement:
--   The P2 M Ground Theory Heights  Heights Pivot Inv Diag adjugate last last a83b68546b0b construction uses the P2 M Ground Theory Heights  Heights Pivot Inv Diag adjugate last last a83b68546b0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/PPivotInvDiag.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/PPivotInvDiag.lean#L25-L30

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_11.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_StatementsCusp
import Definitions.hex_13.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_TransposeEqOfPosSemidef
import Definitions.hex_2f.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PPivotInvDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.PivotInvDiag

theorem P2M_GroundTheory_Heights__Heights_PivotInvDiag_adjugate_last_last_a83b68546b0b {d : ℕ} (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    S.adjugate (Fin.last d) (Fin.last d) = (S.submatrix Fin.castSucc Fin.castSucc).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PivotInvDiag».«adjugate_last_last» := P2M_GroundTheory_Heights__Heights_PivotInvDiag_adjugate_last_last_a83b68546b0b
