-- Prove2me | Theorems.hex_b2.hex_a9.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_qmFrev
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_qmFrev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:38:02.969643+00:00
-- url     : https://prove2.me/theorems/b2a9e151-48ce-56c3-9442-c18df8f2f864
-- title:
--   Smooth Transfer Regularity: gp qm Frev
-- statement:
--   The Smooth Transfer Regularity construction uses the gp qm Frev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GroupEquationsPostHolds.lean#L192-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GroupEquationsPostHolds.lean#L192-L204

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_qmFrev (ℓ : E →L[ℂ] ℂ) (EopE : Fin m → Fin m → (B.Mat k r → E) → B.Mat k r → E)
    (EopC : Fin m → Fin m → (B.Mat k r → ℂ) → B.Mat k r → ℂ)
    (h : ∀ a b (j : ℕ) (f : B.Mat k r → E), ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f →
      ContDiff ℝ (j : WithTop ℕ∞) (EopE a b f) ∧
        (fun g => ℓ (EopE a b f g)) = EopC a b (fun g => ℓ (f g)))
    {t : ℕ} (a b : Fin t → Fin m) (u : ℂ) (f : B.Mat k r → E) (hf : ContDiff ℝ (t : WithTop ℕ∞) f) :
    (fun g => ℓ (Q.qmFrev EopE a b u f g)) = Q.qmFrev EopC a b u (fun g => ℓ (f g)) := by sorry
