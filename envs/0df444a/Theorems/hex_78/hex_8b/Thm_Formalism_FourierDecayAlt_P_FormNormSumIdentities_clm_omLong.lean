-- Prove2me | Theorems.hex_78.hex_8b.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_clm_omLong
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.clm_omLong
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:16:43.385808+00:00
-- url     : https://prove2.me/theorems/788b7ece-2a70-521f-acfb-55a0c50f3c91
-- title:
--   Form Norm Sum Identities: clm om Long
-- statement:
--   The Form Norm Sum Identities construction uses the clm om Long property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrableBlockIntegrand.lean#L128-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrableBlockIntegrand.lean#L128-L135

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

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.clm_omLong [CompleteSpace V] [CompleteSpace W] (L : V →L[ℂ] W) (β : ℂ) (n : ℕ) (Φ : Mat (n + 1) → V)
    (z : ℂ) (hI : Integrable (fun v : UT (n + 1) → ℂ => psi β (superSum (upper v)) • Φ (ptLong (n + 1) z * upper v))
      (muPi β (UT (n + 1)))) :
    L (OmLong β n Φ z) = OmLong β n (fun Z => L (Φ Z)) z := by sorry
