-- Prove2me | Theorems.hex_73.hex_cc.Thm_Formalism_FourierDecayAlt_P_bessel_nonzero_l2
-- name    : Formalism.FourierDecayAlt.P.bessel_nonzero_l2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:41:13.274159+00:00
-- url     : https://prove2.me/theorems/73cca001-25ea-5090-a040-474d2426a765
-- title:
--   P: bessel nonzero l2
-- statement:
--   The P construction uses the bessel nonzero l2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselFunctionalOfSigmaContinuity.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselFunctionalOfSigmaContinuity.lean#L42-L44

import Definitions.hex_1c.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_BesselFunctionBound
import Definitions.hex_51.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiscreteSeriesFormOneReduction
import Definitions.hex_09.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L2NormScaling
import Definitions.hex_07.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbConvDDOfDecDD
import Definitions.hex_f8.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiRegOf
import Definitions.hex_67.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishingOfL2Equivariant
import Definitions.hex_0f.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleAtomicFormOneReduction
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_3c.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNonvanishingFromL2
import Definitions.hex_ce.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FdegOfSchur
import Definitions.hex_5d.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityBundleFromHypotheses
import Definitions.hex_3f.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselFunctionalOfSigmaContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.ThreeDimData

theorem Formalism.FourierDecayAlt.P.bessel_nonzero_l2 : BesselNonvanishingL2 := by sorry
