-- Prove2me | Theorems.hex_72.hex_be.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_polyS
-- name    : Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_polyS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:28:07.546268+00:00
-- url     : https://prove2.me/theorems/72be6f53-907f-5e4e-8af2-4113f8daa91f
-- title:
--   Cut MP: model Place Built2 of poly S
-- statement:
--   The Cut MP construction uses the model Place Built2 of poly S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepDone.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepDone.lean#L27-L29

import Definitions.hex_81.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCModConst
import Definitions.hex_87.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDatumTransit
import Definitions.hex_d0.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCLineNonzero
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Definitions.hex_08.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SsnRepOfOpen2
import Definitions.hex_e8.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoExists
import Definitions.hex_33.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SRaiseSNorm
import Definitions.hex_e7.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaugeConstructionHolds
import Definitions.hex_c9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP

theorem Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_polyS (hJ : JfSmoothDS) (h : JA.SSn.Rep.Core.TC.PolyRadialS) :
    Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 := by sorry
