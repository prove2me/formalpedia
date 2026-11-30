-- Prove2me | Theorems.hex_79.hex_05.Thm_Formalism_FourierDecayAlt_P_bessel_function_bound
-- name    : Formalism.FourierDecayAlt.P.bessel_function_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:18:27.371244+00:00
-- url     : https://prove2.me/theorems/79051caf-2d2b-5fb7-a227-217c943d015d
-- title:
--   P: bessel function bound
-- statement:
--   The P construction uses the bessel function bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/BesselFunctionBound.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/BesselFunctionBound.lean#L18-L18

import Definitions.hex_43.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_IntegrableGNRpowOfLintegralLtTop
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_DoubleCosetDecomposition
import Definitions.hex_cf.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_BesselIntegralConvergenceOfGrowth
import Definitions.hex_bf.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_GrowthSphericalBound
import Definitions.hex_03.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdFixM
import Definitions.hex_26.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_SchurH
import Definitions.hex_bc.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_BeBesselOf
import Definitions.hex_1c.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_BesselFunctionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.bessel_function_bound : Formalism.FourierDecayAlt.ThreeDimData.BeBessel := by sorry
