-- Prove2me | Theorems.hex_b2.hex_f0.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_capLft_post
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_capLft_post
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:38:04.249278+00:00
-- url     : https://prove2.me/theorems/b2f096cd-60ab-59a7-9663-9bdd28da7c3b
-- title:
--   Smooth Transfer Regularity: gp cap Lft post
-- statement:
--   The Smooth Transfer Regularity construction uses the gp cap Lft post property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GroupEquationsPostHolds.lean#L214-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GroupEquationsPostHolds.lean#L214-L220

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_9c.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupEquationsPostHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {m : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_capLft_post (ℓ : E →L[ℂ] ℂ) (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) (w : ℂ) (f : B.Mat k r → E)
    (hf : ContDiff ℝ (m : WithTop ℕ∞) f) :
    (fun g => ℓ (Q.capLft k r Bs w f g)) = Q.capLft k r Bs w (fun g => ℓ (f g)) := by sorry
