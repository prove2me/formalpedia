-- Prove2me | Theorems.hex_af.hex_15.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ssn_Dw_pair
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.ssn_Dw_pair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:56:19.547129+00:00
-- url     : https://prove2.me/theorems/af152760-01f5-5bbb-8ccc-02adc2a94c8e
-- title:
--   JA: ssn Dw pair
-- statement:
--   The JA construction uses the ssn Dw pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddSSnDatumBd.lean#L32-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddSSnDatumBd.lean#L32-L50

import Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
import Definitions.hex_2b.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnChain
import Definitions.hex_79.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnDatumBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂]

theorem Formalism.FourierDecayAlt.P.CutMP.JA.ssn_Dw_pair {U : Set (Mat k r)} (hU : IsOpen U) {f₁ : Mat k r → E₁} {f₂ : Mat k r → E₂}
    (h₁ : CkOn ⊤ (U ∩ GV k r) f₁) (h₂ : CkOn ⊤ (U ∩ GV k r) f₂) :
    ∀ w : List (Bool × Mat k r), (∀ x ∈ w, inLie k r x.2) → ∀ g ∈ GV k r, g ∈ U →
      Dw w (fun g => (f₁ g, f₂ g)) g = (Dw w f₁ g, Dw w f₂ g) := by sorry
