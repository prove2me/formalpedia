-- Prove2me | Theorems.hex_98.hex_59.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_rcAct_fst_mp
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.rcAct_fst_mp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:50:42.722041+00:00
-- url     : https://prove2.me/theorems/98599dfd-6a09-56eb-9643-9ceb3911165b
-- title:
--   Left Fubini Lemmas: rc Act fst mp
-- statement:
--   The Left Fubini Lemmas construction uses the rc Act fst mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCosetActionMeasurePreserving.lean#L120-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCosetActionMeasurePreserving.lean#L120-L130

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

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.rcAct_fst_mp (y : B.Mat k ρ) (hy : ‖y.det‖ = 1) :
    MeasurePreserving (fun c : Fin (2 * ρ + k + 1) → Fin p → ℂ => fun v a => (y * Matrix.of c) v a) volume volume := by sorry
