-- Prove2me | Theorems.hex_cb.hex_4e.Thm_PI_WBL_Cv_BeC_ptDec_DD
-- name    : PI.WBL.Cv.BeC.ptDec_DD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:46:02.910059+00:00
-- url     : https://prove2.me/theorems/cb4e2b8b-7eae-561c-8a2f-44528379d738
-- title:
--   Be C: pt Dec DD
-- statement:
--   The Be C construction uses the pt Dec DD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/NonnegNormSums/SumNonnegNorms.lean#L247-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/NonnegNormSums/SumNonnegNorms.lean#L247-L257

import Definitions.hex_da.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PsiMulStar
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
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
open PI PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]

theorem PI.WBL.Cv.BeC.ptDec_DD {z : Fin (2 * r + k + 1) → ℂ} {σ : Mx k r → (H →L[ℂ] H)} {a : ℝ} (hG : GrpF k r z)
    (hσ : SigU σ) (ha : 1 ≤ a) {w0 : H} (h0 : PtB σ a w0) :
    PtDec σ a (fun v => v ∈ Formalism.MainNotions.BridgeLemma₄.DDsp σ w0) := by sorry
