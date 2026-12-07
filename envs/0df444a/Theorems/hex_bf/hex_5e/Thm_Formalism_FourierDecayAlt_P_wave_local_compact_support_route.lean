-- Prove2me | Theorems.hex_bf.hex_5e.Thm_Formalism_FourierDecayAlt_P_wave_local_compact_support_route
-- name    : Formalism.FourierDecayAlt.P.wave_local_compact_support_route
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:23:54.949607+00:00
-- url     : https://prove2.me/theorems/bf5e2a36-e584-5781-acb2-e165ee484bf9
-- title:
--   P: wave local compact support route
-- statement:
--   The P construction uses the wave local compact support route property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WaveLocalPositiveCompactSupport.lean#L40-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WaveLocalPositiveCompactSupport.lean#L40-L76

import Definitions.hex_f6.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockKWaveC
import Definitions.hex_e1.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPosCompactSupport
import Definitions.hex_e6.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeStandardCompact
import Definitions.hex_06.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorIsomorphismCompactSupport
import Definitions.hex_0d.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocalPositiveCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBL

theorem Formalism.FourierDecayAlt.P.wave_local_compact_support_route : Formalism.FourierDecayAlt.P.PBL.WaveLocBC := by sorry
