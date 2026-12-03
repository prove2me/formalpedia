-- Prove2me | Theorems.hex_78.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dual_index
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.dual_index
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:54:08.689395+00:00
-- url     : https://prove2.me/theorems/78129a23-6517-5dd4-a5cc-438e36da5b11
-- title:
--   Trace Integrality: dual index
-- statement:
--   The Trace Integrality construction uses the dual index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsDual.lean#L108-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsDual.lean#L108-L116

import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.dual_index (D : D7) : DualIdx D := by sorry
