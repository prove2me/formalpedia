-- Prove2me | Theorems.hex_90.hex_d5.Thm_Formalism_FourierDecayAlt_P_germ_rate_bound
-- name    : Formalism.FourierDecayAlt.P.germ_rate_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:52:45.246851+00:00
-- url     : https://prove2.me/theorems/90d558fb-8661-597e-9dc4-eec3ce6dcb45
-- title:
--   P: germ rate bound
-- statement:
--   The P construction uses the germ rate bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermRateBound.lean#L4-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermRateBound.lean#L4-L5

import Definitions.hex_08.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateTopBound
import Definitions.hex_c3.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateLowerBound
import Definitions.hex_6d.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem Formalism.FourierDecayAlt.P.germ_rate_bound : Formalism.FourierDecayAlt.P.GermFibreKernels.GermRateB := by sorry
