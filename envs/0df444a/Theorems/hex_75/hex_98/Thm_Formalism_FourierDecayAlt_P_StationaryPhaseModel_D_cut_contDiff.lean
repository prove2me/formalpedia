-- Prove2me | Theorems.hex_75.hex_98.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_D_cut_contDiff
-- name    : Formalism.FourierDecayAlt.P.StationaryPhaseModel.D_cut_contDiff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:11:43.331134+00:00
-- url     : https://prove2.me/theorems/7598da60-e0b1-4bc0-ac9d-26b9ec217bbf
-- title:
--   Stationary Phase Model: D cut cont Diff
-- statement:
--   The Stationary Phase Model construction uses the D cut cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StationaryPhaseModel.lean#L1179-L1181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StationaryPhaseModel.lean#L1179-L1181

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_25.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaussianHessianIntegral
import Definitions.hex_42.hex_37.Def_Lemmata_GeneralBFactSecondBisForm_Goal1
import Definitions.hex_47.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StationaryPhaseModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.G MeasureTheory Filter Topology Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StationaryPhaseModel
noncomputable section

theorem Formalism.FourierDecayAlt.P.StationaryPhaseModel.D_cut_contDiff (d : ℕ) {ρ : ℝ} (h : 0 < ρ) (n : ℕ) : ContDiff ℝ n (cutB d ρ) := by sorry
