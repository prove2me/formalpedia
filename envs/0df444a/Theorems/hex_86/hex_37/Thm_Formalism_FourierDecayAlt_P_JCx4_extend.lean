-- Prove2me | Theorems.hex_86.hex_37.Thm_Formalism_FourierDecayAlt_P_JCx4_extend
-- name    : Formalism.FourierDecayAlt.P.JCx4.extend
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:44:22.236777+00:00
-- url     : https://prove2.me/theorems/8637396e-56d5-553a-810e-9055853927fb
-- title:
--   JCx4: extend
-- statement:
--   The JCx4 construction uses the extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L915-L955
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L915-L955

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

theorem Formalism.FourierDecayAlt.P.JCx4.extend {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (mm : ℕ) (x : Mat k r → E)
    (hx : CkOn (mm : ℕ∞) (GV k r) x) (z z' : Fin (2 * r + k + 1) → ℂ) (ε : ℝ) (hε : 0 < ε)
    (hsupp : ∀ g ∈ GV k r, x g ≠ 0 → ε ≤ Gf k r z z' g) (R : ℝ) (hR : 0 < R) :
    ∃ X : Mat k r → E, ContDiff ℝ ((mm : ℕ∞) : WithTop ℕ∞) X ∧ HasCompactSupport X ∧
      (∀ g ∈ GV k r, X g = Formalism.FourierDecayAlt.P.JCx2.pdPhi (R⁻¹ • g) • x g) ∧ ∀ g, X g ≠ 0 → ε / 2 < Gf k r z z' g := by sorry
