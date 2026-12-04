-- Prove2me | Theorems.hex_75.hex_4a.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_FExpR_rdV_congr
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpR.rdV_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:29:34.135383+00:00
-- url     : https://prove2.me/theorems/754af93d-472b-56d7-8413-fbe04ea01109
-- title:
--   FExp R: rd V congr
-- statement:
--   The FExp R construction uses the rd V congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightGeneratorWordEvaluation.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightGeneratorWordEvaluation.lean#L55-L66

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_d6.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightGeneratorWordEvaluation
import Theorems.hex_64.hex_8e.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_rdV_congr
import Theorems.hex_6f.hex_26.Thm_Formalism_FourierDecayAlt_P_Qx8_rdV_congr
import Theorems.hex_46.hex_8c.Thm_QmCapCommW_rdV_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpR
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpR.rdV_congr {O : Set (B.Mat k r)} (hO : IsOpen O) {φ ψ : B.Mat k r → E}
    (he : ∀ y ∈ O, y ∈ B.GV k r → φ y = ψ y) {x X : B.Mat k r} (hx : x ∈ O) (hxG : x ∈ B.GV k r)
    (hX : B.inLie k r X) : RdV X φ x = RdV X ψ x := by sorry
