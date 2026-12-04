-- Prove2me | Theorems.hex_74.hex_d3.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_positive_domain_is_domain
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.positive_domain_is_domain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:24:15.979355+00:00
-- url     : https://prove2.me/theorems/74d37481-d297-5dfa-9546-c656880ec968
-- title:
--   Smooth Transfer Regularity: positive domain is domain
-- statement:
--   The Smooth Transfer Regularity construction uses the positive domain is domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDomainIsDomain.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDomainIsDomain.lean#L9-L10

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_66.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDomainIsDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.positive_domain_is_domain : IsDomOmPlus := by sorry
