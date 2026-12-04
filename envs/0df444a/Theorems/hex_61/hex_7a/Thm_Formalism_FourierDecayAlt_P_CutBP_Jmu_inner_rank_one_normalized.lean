-- Prove2me | Theorems.hex_61.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_inner_rank_one_normalized
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.inner_rank_one_normalized
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:55:28.509477+00:00
-- url     : https://prove2.me/theorems/617af449-f860-5da4-bd28-855557dc6795
-- title:
--   Jmu: inner rank one normalized
-- statement:
--   The Jmu construction uses the inner rank one normalized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmu.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmu.lean#L64-L74

import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_88.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
attribute [instance] JDat.h1 JDat.h2 JDat.h3
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.inner_rank_one_normalized (A : JDat k r Wp Wq) (hl : A.l A.w0 ≠ 0) (hl' : A.l' A.w0 ≠ 0) :
    ⟪A.l A.w0, (((‖A.l A.w0‖ ^ 2 * ‖A.l' A.w0‖ ^ 2)⁻¹ : ℝ) : ℂ) •
      (innerSL ℂ (A.l' A.w0)).smulRight (A.l A.w0) (A.l' A.w0)⟫_ℂ = 1 := by sorry
