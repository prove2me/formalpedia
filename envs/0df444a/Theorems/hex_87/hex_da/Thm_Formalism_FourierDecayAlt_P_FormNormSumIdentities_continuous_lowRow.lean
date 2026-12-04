-- Prove2me | Theorems.hex_87.hex_da.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_continuous_lowRow
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.continuous_lowRow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:11:29.58227+00:00
-- url     : https://prove2.me/theorems/87da983a-80b8-56c0-a21a-6ff85b82903a
-- title:
--   Form Norm Sum Identities: continuous low Row
-- statement:
--   The Form Norm Sum Identities construction uses the continuous low Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrableBlockIntegrand.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrableBlockIntegrand.lean#L21-L23

import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_ea.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitTailEstimates
import Definitions.hex_ce.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WirtingerIntegrationByParts
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_71.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableBlockIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.G MeasureTheory Filter
noncomputable section
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.continuous_lowRow (n : ℕ) : Continuous (fun a : Fin n → ℂ => lowRow a) := by sorry
