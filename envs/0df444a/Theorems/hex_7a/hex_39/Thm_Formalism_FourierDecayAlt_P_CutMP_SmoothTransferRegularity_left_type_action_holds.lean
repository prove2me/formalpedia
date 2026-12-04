-- Prove2me | Theorems.hex_7a.hex_39.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_left_type_action_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.left_type_action_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:46:58.048682+00:00
-- url     : https://prove2.me/theorems/7a392108-0ac0-5065-8ba9-f5afc5d9380c
-- title:
--   Smooth Transfer Regularity: left type action holds
-- statement:
--   The Smooth Transfer Regularity construction uses the left type action holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftTypeActionHolds.lean#L93-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftTypeActionHolds.lean#L93-L109

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_85.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftTypeAction
import Definitions.hex_d0.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftTypeActionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.left_type_action_holds : LeftTypeAction0 := by sorry
