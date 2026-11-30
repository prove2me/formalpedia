-- Prove2me | Theorems.hex_c9.hex_85.Thm_Formalism_MainNotions_S_Pv_BetaCut_betaInfCoef_ne_zero
-- name    : Formalism.MainNotions.S.Pv.BetaCut.betaInfCoef_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:33:36.306624+00:00
-- url     : https://prove2.me/theorems/c9855716-3741-5097-945f-135fafa5614a
-- title:
--   Beta Cut: beta Inf Coef ne zero
-- statement:
--   The Beta Cut construction uses the beta Inf Coef ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/RowsFinalBetaInf.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/RowsFinalBetaInf.lean#L6-L6

import Definitions.hex_bd.hex_a7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BetaInfCoefNZ
import Definitions.hex_26.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_SchurH
import Definitions.hex_0b.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalBetaInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.BetaCut

theorem Formalism.MainNotions.S.Pv.BetaCut.betaInfCoef_ne_zero : BetaInfCoefNZ := by sorry
