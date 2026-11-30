-- Prove2me | Theorems.hex_c0.hex_b5.Thm_PI_WBL_Cv_ell_mul
-- name    : PI.WBL.Cv.ell_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:10:06.014456+00:00
-- url     : https://prove2.me/theorems/c0b553a8-204c-5932-8b2b-fb1906773bfc
-- title:
--   Cv: ell mul
-- statement:
--   The Cv construction uses the ell mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselUnitNorm/BesselNormSteps/BesselLine/ConvPsi.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselUnitNorm/BesselNormSteps/BesselLine/ConvPsi.lean#L91-L94

import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_91.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ}

theorem PI.WBL.Cv.ell_mul {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {n m : Mx k r} (hn : n ∈ Nset k r)
    (hm : m ∈ Nset k r) : ell k r z (n * m) = ell k r z n + ell k r z m := by sorry
