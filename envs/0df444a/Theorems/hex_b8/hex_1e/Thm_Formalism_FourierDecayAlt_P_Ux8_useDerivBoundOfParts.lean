-- Prove2me | Theorems.hex_b8.hex_1e.Thm_Formalism_FourierDecayAlt_P_Ux8_useDerivBoundOfParts
-- name    : Formalism.FourierDecayAlt.P.Ux8.useDerivBoundOfParts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T16:37:00.322052+00:00
-- url     : https://prove2.me/theorems/b81e8e5b-327f-4d78-aacb-2abf927ab276
-- title:
--   Ux8: use Deriv Bound Of Parts
-- statement:
--   The Ux8 construction uses the use Deriv Bound Of Parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SeminormCompletion.lean#L174-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SeminormCompletion.lean#L174-L220

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Ux8

theorem Formalism.FourierDecayAlt.P.Ux8.useDerivBoundOfParts : UseDerivBoundOfParts := by sorry
