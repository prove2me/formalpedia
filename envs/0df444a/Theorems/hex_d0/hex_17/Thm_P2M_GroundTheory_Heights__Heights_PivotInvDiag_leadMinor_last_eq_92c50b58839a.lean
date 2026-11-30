-- Prove2me | Theorems.hex_d0.hex_17.Thm_P2M_GroundTheory_Heights__Heights_PivotInvDiag_leadMinor_last_eq_92c50b58839a
-- name    : P2M_GroundTheory_Heights__Heights_PivotInvDiag_leadMinor_last_eq_92c50b58839a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:24.606352+00:00
-- url     : https://prove2.me/theorems/d017f08e-b232-5130-997e-c95810041705
-- title:
--   P2 M Ground Theory Heights  Heights Pivot Inv Diag lead Minor last eq 92c50b58839a: P2 M Ground Theory Heights  Heights Pivot Inv Diag lead Minor last eq 92c50b58839a
-- statement:
--   The P2 M Ground Theory Heights  Heights Pivot Inv Diag lead Minor last eq 92c50b58839a construction uses the P2 M Ground Theory Heights  Heights Pivot Inv Diag lead Minor last eq 92c50b58839a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/PPivotInvDiag.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/PPivotInvDiag.lean#L15-L23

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

theorem P2M_GroundTheory_Heights__Heights_PivotInvDiag_leadMinor_last_eq_92c50b58839a (hLL : LeadMinorLeading.Statement) (hLB : LeadMinorBasic.Statement)
    (d : ℕ) (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    leadMinor S d = (S.submatrix Fin.castSucc Fin.castSucc).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PivotInvDiag».«leadMinor_last_eq» := P2M_GroundTheory_Heights__Heights_PivotInvDiag_leadMinor_last_eq_92c50b58839a
