-- Prove2me | Theorems.hex_9c.hex_80.Thm_Formalism_FourierDecayAlt_P_bessel_integral_convergence_of_growth
-- name    : Formalism.FourierDecayAlt.P.bessel_integral_convergence_of_growth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:32:35.362162+00:00
-- url     : https://prove2.me/theorems/9c80591e-67e4-5d00-a728-5ffec686b2cf
-- title:
--   P: bessel integral convergence of growth
-- statement:
--   The P construction uses the bessel integral convergence of growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/BesselIntegralConvergenceOfGrowth.lean#L36-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/BesselIntegralConvergenceOfGrowth.lean#L36-L79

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

theorem Formalism.FourierDecayAlt.P.bessel_integral_convergence_of_growth (hGS : Formalism.FourierDecayAlt.ThreeDimData.GrowthS) : Formalism.FourierDecayAlt.ThreeDimData.BeConv := by sorry
