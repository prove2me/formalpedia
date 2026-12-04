-- Prove2me | Theorems.hex_76.hex_87.Thm_Formalism_FourierDecayAlt_P_JCx4_dlr_bound
-- name    : Formalism.FourierDecayAlt.P.JCx4.dlr_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:21:40.762848+00:00
-- url     : https://prove2.me/theorems/76870795-c0a2-5ce7-8c7d-57dee9705207
-- title:
--   JCx4: dlr bound
-- statement:
--   The JCx4 construction uses the dlr bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L677-L713
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L677-L713

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4

theorem Formalism.FourierDecayAlt.P.JCx4.dlr_bound {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Mat k r → E, ContDiff ℝ ((m : ℕ∞) : WithTop ℕ∞) f →
      ∀ u v : List (Mat k r), (∀ X ∈ u, unitLie k r X) → (∀ X ∈ v, unitLie k r X) → u.length + v.length ≤ m →
        ∀ g : Mat k r, ‖dLR u v f g‖ ≤
          C * (1 + ‖g‖) ^ m * ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i f g‖ := by sorry
