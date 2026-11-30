-- Prove2me | Theorems.hex_63.hex_5f.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_det_actLin
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.det_actLin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:58:35.135397+00:00
-- url     : https://prove2.me/theorems/635fcff7-9f1d-4bc1-835d-48fc563bfc10
-- title:
--   Left Fubini Lemmas: det act Lin
-- statement:
--   The Left Fubini Lemmas construction uses the det act Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCosetActionMeasurePreserving.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCosetActionMeasurePreserving.lean#L110-L118

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.det_actLin (y : B.Mat k ρ) : LinearMap.det (actLin (p := p) y) = y.det ^ p := by sorry
