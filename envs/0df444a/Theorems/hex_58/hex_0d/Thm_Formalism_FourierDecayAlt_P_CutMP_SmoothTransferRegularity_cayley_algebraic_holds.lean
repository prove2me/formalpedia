-- Prove2me | Theorems.hex_58.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_cayley_algebraic_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.cayley_algebraic_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:55:34.00695+00:00
-- url     : https://prove2.me/theorems/580d9ec3-bed7-5f92-ac79-4752442ad235
-- title:
--   Smooth Transfer Regularity: cayley algebraic holds
-- statement:
--   The Smooth Transfer Regularity construction uses the cayley algebraic holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleyAlgebraicHolds.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleyAlgebraicHolds.lean#L111-L115

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_d4.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CayleyAlgebraicHolds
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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.cayley_algebraic_holds : CayAlg := by sorry
