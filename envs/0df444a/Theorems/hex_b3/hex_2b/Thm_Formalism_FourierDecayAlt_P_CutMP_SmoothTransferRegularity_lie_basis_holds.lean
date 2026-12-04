-- Prove2me | Theorems.hex_b3.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_lie_basis_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.lie_basis_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:32:24.133029+00:00
-- url     : https://prove2.me/theorems/b32b2678-fe3f-5712-a0cf-5e0e7d3d106e
-- title:
--   Smooth Transfer Regularity: lie basis holds
-- statement:
--   The Smooth Transfer Regularity construction uses the lie basis holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LieBasisHolds.lean#L34-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LieBasisHolds.lean#L34-L49

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_3e.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBasisHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.lie_basis_holds : LieBasis := by sorry
