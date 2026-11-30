-- Prove2me | Theorems.hex_b9.hex_3a.Thm_Formalism_FourierDecayAlt_P_JFxB_jf_cVWordSum_alt
-- name    : Formalism.FourierDecayAlt.P.JFxB.jf_cVWordSum_alt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:57:45.701155+00:00
-- url     : https://prove2.me/theorems/b93a443c-1933-50f7-97de-57f1f42b6193
-- title:
--   JFx B: jf c VWord Sum alt
-- statement:
--   The JFx B construction uses the jf c VWord Sum alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JfCVUnderIntOfParts.lean#L354-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JfCVUnderIntOfParts.lean#L354-L354

import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_15.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfCVUnderIntOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section

theorem Formalism.FourierDecayAlt.P.JFxB.jf_cVWordSum_alt : Formalism.FourierDecayAlt.JF.CVWordSum := by sorry
