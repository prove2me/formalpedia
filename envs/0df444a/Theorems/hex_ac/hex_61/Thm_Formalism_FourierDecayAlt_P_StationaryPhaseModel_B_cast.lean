-- Prove2me | Theorems.hex_ac.hex_61.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_B_cast
-- name    : Formalism.FourierDecayAlt.P.StationaryPhaseModel.B_cast
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:28:38.112053+00:00
-- url     : https://prove2.me/theorems/ac617b51-9931-4d29-b3d3-7a319a8e4d81
-- title:
--   Stationary Phase Model: B cast
-- statement:
--   The Stationary Phase Model construction uses the B cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StationaryPhaseModel.lean#L496-L498
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StationaryPhaseModel.lean#L496-L498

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
open Formalism.FourierDecayAlt.G MeasureTheory Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StationaryPhaseModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Formalism.FourierDecayAlt.P.StationaryPhaseModel.B_cast {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set E} {w : E → ℝ} {m m' : ℤ} {N : ℕ}
    {K K' : ℝ} {f : E → F} (h : Sym A w m N K f) (hm : m = m') (hK : K = K') : Sym A w m' N K' f := by sorry
