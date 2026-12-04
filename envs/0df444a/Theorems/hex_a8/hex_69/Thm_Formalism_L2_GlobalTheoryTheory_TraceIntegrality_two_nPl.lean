-- Prove2me | Theorems.hex_a8.hex_69.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_two_nPl
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.two_nPl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:55:43.278937+00:00
-- url     : https://prove2.me/theorems/a869c976-46d2-5a10-846a-b3b796076048
-- title:
--   Trace Integrality: two n Pl
-- statement:
--   The Trace Integrality construction uses the two n Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ShortAtMeanLog.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ShortAtMeanLog.lean#L44-L51

import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_e1.hex_12.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ColumnParametrizationOffDiagonal
import Definitions.hex_14.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ShortAtMeanLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree Formalism.HN

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.two_nPl (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] : 2 * nPl E = Module.finrank ℚ E := by sorry
