-- Prove2me | Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_FExpL_hasDerivAt_of_extL
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL.hasDerivAt_of_extL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:33:03.098506+00:00
-- url     : https://prove2.me/theorems/6544c977-2de1-518e-93f3-6dc7faefd189
-- title:
--   FExp L: has Deriv At of ext L
-- statement:
--   The FExp L construction uses the has Deriv At of ext L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftGeneratorWordEvaluation.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftGeneratorWordEvaluation.lean#L41-L53

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_41.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftGeneratorWordEvaluation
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
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL.hasDerivAt_of_extL {φ F : B.Mat k r → E} {U : Set (B.Mat k r)} (hU : IsOpen U) {g X : B.Mat k r}
    (hg : g ∈ U) (hgG : g ∈ B.GV k r) (hX : B.inLie k r X) (hF : DifferentiableAt ℝ F g)
    (he : ∀ x ∈ U, x ∈ B.GV k r → φ x = F x) :
    HasDerivAt (fun t : ℝ => φ (NormedSpace.exp ((t : ℂ) • X) * g)) (fderiv ℝ F g (X * g)) 0 := by sorry
