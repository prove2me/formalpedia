-- Prove2me | Theorems.hex_63.hex_c5.Thm_PI_WBL_Cv_BeC_inner_sig
-- name    : PI.WBL.Cv.BeC.inner_sig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:06:12.478196+00:00
-- url     : https://prove2.me/theorems/63c5d1c1-39e7-5214-808a-4156a3af1099
-- title:
--   Be C: inner sig
-- statement:
--   The Be C construction uses the inner sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/NonnegNormSums/SumNonnegNorms.lean#L176-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/NonnegNormSums/SumNonnegNorms.lean#L176-L178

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

theorem PI.WBL.Cv.BeC.inner_sig {σ : Mx k r → (H →L[ℂ] H)} (hσ : SigU σ) {y : Mx k r} (hy : y ∈ UH (Hpk k r)) (u u' : H) :
    ⟪σ y u, σ y u'⟫_ℂ = ⟪u, u'⟫_ℂ := by sorry
