-- Prove2me | Theorems.hex_5a.hex_08.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_plusPosOfParts
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.plusPosOfParts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:32:34.159351+00:00
-- url     : https://prove2.me/theorems/5a086f88-076c-5f5b-8d11-ab4352bc9fe6
-- title:
--   Level Point Coordinates: plus Pos Of Parts
-- statement:
--   The Level Point Coordinates construction uses the plus Pos Of Parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EventuallyLevelPointMemOpen.lean#L112-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EventuallyLevelPointMemOpen.lean#L112-L252

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_62.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootVectorActionCutoff
import Definitions.hex_b2.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHead
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Definitions.hex_4d.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EventuallyLevelPointMemOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.plusPosOfParts : CutHL.PlusPosOfParts := by sorry
