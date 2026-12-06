-- Prove2me | Theorems.hex_9a.hex_83.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_hpartLevi
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.hpartLevi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:07:45.991421+00:00
-- url     : https://prove2.me/theorems/9a83c480-0cdb-5787-a0bd-a81785b9703e
-- title:
--   Levi Exponential: hpart Levi
-- statement:
--   The Levi Exponential construction uses the hpart Levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SandwichApply.lean#L48-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SandwichApply.lean#L48-L68

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_8b.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SandwichApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.hpartLevi : HpartLevi := by sorry
