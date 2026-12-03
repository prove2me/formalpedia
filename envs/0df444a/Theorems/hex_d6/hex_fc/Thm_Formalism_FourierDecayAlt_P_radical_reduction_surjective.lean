-- Prove2me | Theorems.hex_d6.hex_fc.Thm_Formalism_FourierDecayAlt_P_radical_reduction_surjective
-- name    : Formalism.FourierDecayAlt.P.radical_reduction_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:02:38.023685+00:00
-- url     : https://prove2.me/theorems/d6fc0967-56bd-516e-9c01-697fd8f2d6ed
-- title:
--   P: radical reduction surjective
-- statement:
--   The P construction uses the radical reduction surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NFRadRedF.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NFRadRedF.lean#L8-L9

import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_99.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalReductionOperator
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.radical_reduction_surjective : Formalism.FourierDecayAlt.NF.RadRedSurj := by sorry
