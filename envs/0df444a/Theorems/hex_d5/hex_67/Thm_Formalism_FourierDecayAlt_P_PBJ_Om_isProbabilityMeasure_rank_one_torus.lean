-- Prove2me | Theorems.hex_d5.hex_67.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_isProbabilityMeasure_rank_one_torus
-- name    : Formalism.FourierDecayAlt.P.PBJ.Om.isProbabilityMeasure_rank_one_torus
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:07.367457+00:00
-- url     : https://prove2.me/theorems/d567bd3d-44b3-552c-bb16-c880470ee173
-- title:
--   Om: is Probability Measure rank one torus
-- statement:
--   The Om construction uses the is Probability Measure rank one torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L133-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L133-L139

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om

theorem Formalism.FourierDecayAlt.P.PBJ.Om.isProbabilityMeasure_rank_one_torus : IsProbabilityMeasure (volume : Measure (U.XiH 1 0 (1 : Equiv.Perm (Fin 1)))) := by sorry
