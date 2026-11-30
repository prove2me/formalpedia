-- Prove2me | Theorems.hex_72.hex_ee.Thm_Formalism_FourierDecayAlt_P_S3dx4_quadConv_of
-- name    : Formalism.FourierDecayAlt.P.S3dx4.quadConv_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:30:47.525212+00:00
-- url     : https://prove2.me/theorems/72eec7bf-45df-5030-9e89-d8b20c6b6ce3
-- title:
--   S3dx4: quad Conv of
-- statement:
--   The S3dx4 construction uses the quad Conv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RegularityBundleFromHypotheses.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RegularityBundleFromHypotheses.lean#L12-L16

import Definitions.hex_a0.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeSS
import Definitions.hex_5d.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityBundleFromHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData

theorem Formalism.FourierDecayAlt.P.S3dx4.quadConv_of (hSch : SchurH) (hNIs : NormIdSm) (hNI : NormInv) (hGS : GrowthS) (hGG : GrowthG)
    (hDD : DecDD) (hBC : BeConv) : More.QuadConv := by sorry
