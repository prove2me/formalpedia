-- Prove2me | Theorems.hex_87.hex_c3.Thm_Formalism_FourierDecayAlt_P_dsigW_eq_bessel_integrability
-- name    : Formalism.FourierDecayAlt.P.dsigW_eq_bessel_integrability
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:32:35.54916+00:00
-- url     : https://prove2.me/theorems/87c36162-502a-5146-8d45-79af4dd179d7
-- title:
--   P: dsig W eq bessel integrability
-- statement:
--   The P construction uses the dsig W eq bessel integrability property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/BesselIntegralConvergenceOfGrowth.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/BesselIntegralConvergenceOfGrowth.lean#L27-L34

import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_b4.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_IntegrandCont
import Definitions.hex_da.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_IsHaarOnUWsetOfIsHaarOnOfUnivEqOne
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_23.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvSig
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Definitions.hex_91.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPsi
import Definitions.hex_cf.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_BesselIntegralConvergenceOfGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.dsigW_eq_bessel_integrability {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Formalism.FourierDecayAlt.ThreeDimData.Mx k r → (H →L[ℂ] H)) :
    ∀ (W : List (Formalism.FourierDecayAlt.ThreeDimData.Mx k r)) (w : H), PI.UpqRep.dsigW (k := k) (r := r) σ W w = Formalism.MainNotions.S.dsigW σ W w
  := by sorry
