-- Prove2me | Theorems.hex_d7.hex_d0.Thm_Formalism_FourierDecayAlt_P_head_weight_at_of_exists
-- name    : Formalism.FourierDecayAlt.P.head_weight_at_of_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:02:22.790055+00:00
-- url     : https://prove2.me/theorems/d7d0fa5c-de7f-5d56-abb3-4478fe12733c
-- title:
--   P: head weight at of exists
-- statement:
--   The P construction uses the head weight at of exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadWeightAtOfExists.lean#L96-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadWeightAtOfExists.lean#L96-L169

import Definitions.hex_63.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CastVMulVecLift
import Definitions.hex_2c.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetCornerMatrixLevelZero
import Definitions.hex_1e.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadWeightAtOfExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Finset Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexOrder

theorem Formalism.FourierDecayAlt.P.head_weight_at_of_exists : DiagonalScalarMatrices.HeadWeightAtOfEx := by sorry
