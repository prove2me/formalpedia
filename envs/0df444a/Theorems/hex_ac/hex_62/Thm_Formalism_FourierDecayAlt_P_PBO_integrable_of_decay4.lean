-- Prove2me | Theorems.hex_ac.hex_62.Thm_Formalism_FourierDecayAlt_P_PBO_integrable_of_decay4
-- name    : Formalism.FourierDecayAlt.P.PBO.integrable_of_decay4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:20:49.298147+00:00
-- url     : https://prove2.me/theorems/ac62cd27-9812-56e6-ab15-0275f757d9da
-- title:
--   PBO: integrable of decay4
-- statement:
--   The PBO construction uses the integrable of decay4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrableOfDecay4.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrableOfDecay4.lean#L43-L51

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_c0.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorIsomorphismLevels
import Definitions.hex_78.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVstep
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_4f.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableOfDecay4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.PBO.integrable_of_decay4 {φ : ℂ → ℂ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ t, ‖φ t‖ ≤ C * (1 + ‖t‖) ^ (-4 : ℤ)) : Integrable φ := by sorry
