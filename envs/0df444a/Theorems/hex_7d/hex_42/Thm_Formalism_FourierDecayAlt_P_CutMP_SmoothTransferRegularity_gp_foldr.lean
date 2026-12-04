-- Prove2me | Theorems.hex_7d.hex_42.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_foldr
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_foldr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:37:55.852653+00:00
-- url     : https://prove2.me/theorems/7d42cf01-263e-5f2a-83b0-89abc50275d1
-- title:
--   Smooth Transfer Regularity: gp foldr
-- statement:
--   The Smooth Transfer Regularity construction uses the gp foldr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GroupEquationsPostHolds.lean#L123-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GroupEquationsPostHolds.lean#L123-L148

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_9c.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupEquationsPostHolds
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_foldr (ℓ : E →L[ℂ] ℂ) (EopE : Fin m → Fin m → (B.Mat k r → E) → B.Mat k r → E)
    (EopC : Fin m → Fin m → (B.Mat k r → ℂ) → B.Mat k r → ℂ)
    (h : ∀ a b (j : ℕ) (f : B.Mat k r → E), ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f →
      ContDiff ℝ (j : WithTop ℕ∞) (EopE a b f) ∧
        (fun g => ℓ (EopE a b f g)) = EopC a b (fun g => ℓ (f g))) :
    ∀ (qs : List (ℂ × Fin m × Fin m)) (j : ℕ) (f : B.Mat k r → E),
      ContDiff ℝ ((j + qs.length : ℕ) : WithTop ℕ∞) f →
      ContDiff ℝ (j : WithTop ℕ∞) ((qs.map (gpLtr EopE)).foldr (fun T h => T h) f) ∧
      (fun g => ℓ ((qs.map (gpLtr EopE)).foldr (fun T h => T h) f g)) =
        (qs.map (gpLtr EopC)).foldr (fun T h => T h) (fun g => ℓ (f g))
  := by sorry
