-- Prove2me | Theorems.hex_be.hex_0b.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_adjoint_rho_action
-- name    : Formalism.FourierDecayAlt.P.CutSE.spectral_adjoint_rho_action
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:35:02.528974+00:00
-- url     : https://prove2.me/theorems/be0b4fb8-c35a-5543-83b0-d040fbab39cb
-- title:
--   Cut SE: spectral adjoint rho action
-- statement:
--   The Cut SE construction uses the spectral adjoint rho action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSRhvR.lean#L116-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSRhvR.lean#L116-L150

import Definitions.hex_61.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSRhR
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_ff.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSRhvR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
open RhRPf RhvRPf

theorem Formalism.FourierDecayAlt.P.CutSE.spectral_adjoint_rho_action : RDSRhvR := by sorry
