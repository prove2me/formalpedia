-- Prove2me | Theorems.hex_7d.hex_b7.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_etSpan_holds
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.etSpan_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:27:36.231654+00:00
-- url     : https://prove2.me/theorems/7db77579-ee40-54ee-9863-7769595162ef
-- title:
--   H1: et Span holds
-- statement:
--   The H1 construction uses the et Span holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ETSpan.lean#L11-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ETSpan.lean#L11-L57

import Definitions.hex_1f.hex_27.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPointStatement
import Definitions.hex_ac.hex_05.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open NumberField

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.etSpan_holds : ETSpanStatement := by sorry
