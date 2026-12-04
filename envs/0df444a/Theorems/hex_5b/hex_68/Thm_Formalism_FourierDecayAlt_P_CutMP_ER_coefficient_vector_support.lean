-- Prove2me | Theorems.hex_5b.hex_68.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_coefficient_vector_support
-- name    : Formalism.FourierDecayAlt.P.CutMP.ER.coefficient_vector_support
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:20:17.109002+00:00
-- url     : https://prove2.me/theorems/5b68e518-10dc-55f0-a6bc-e5d619d58eec
-- title:
--   ER: coefficient vector support
-- statement:
--   The ER construction uses the coefficient vector support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCV.lean#L56-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCV.lean#L56-L78

import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Definitions.hex_bb.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVInCC
import Definitions.hex_04.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVLocal
import Definitions.hex_a7.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnFoldRev
import Definitions.hex_c7.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CasimirEigenvalueCoefficients
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_31.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.ER.coefficient_vector_support : CVSupp := by sorry
