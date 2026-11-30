-- Prove2me | Theorems.hex_a8.hex_ef.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_rcAct_cont
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.rcAct_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:11:32.340153+00:00
-- url     : https://prove2.me/theorems/a8efe30e-d7f8-5131-b585-fffa13cc5bef
-- title:
--   Left Fubini Lemmas: rc Act cont
-- statement:
--   The Left Fubini Lemmas construction uses the rc Act cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCosetActionMeasurePreserving.lean#L142-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCosetActionMeasurePreserving.lean#L142-L152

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

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.rcAct_cont {k p ρ : ℕ} :
    Continuous (fun q : Mt k ρ × U.RC k p ρ => rcAct (Matrix.of q.1) q.2) := by sorry
