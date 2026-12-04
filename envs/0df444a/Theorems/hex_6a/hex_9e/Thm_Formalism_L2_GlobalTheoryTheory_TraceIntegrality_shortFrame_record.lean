-- Prove2me | Theorems.hex_6a.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_shortFrame_record
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.shortFrame_record
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:26:23.571021+00:00
-- url     : https://prove2.me/theorems/6a9e460c-c574-54d8-a6e7-0bfc577a8bbb
-- title:
--   Trace Integrality: short Frame record
-- statement:
--   The Trace Integrality construction uses the short Frame record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean#L131-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean#L131-L157

import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
import Definitions.hex_b6.hex_0a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortSpan
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.shortFrame_record (D : D7) (u : D.what₂.Word) :
    (∀ i ≤ D.R.m, ShortFrame (D.sp.X i) (Tu D u ^ (2 * D.R.f)) (msRho D u 90 (D.R.N i))) ∧
    ShortFrame D.sp.X' 1 (msRho D u 90 (D.R.N D.R.m - 1)) := by sorry
