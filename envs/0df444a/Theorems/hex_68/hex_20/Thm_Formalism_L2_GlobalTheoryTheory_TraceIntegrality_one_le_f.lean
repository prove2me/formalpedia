-- Prove2me | Theorems.hex_68.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_one_le_f
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.one_le_f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:53:59.547181+00:00
-- url     : https://prove2.me/theorems/6820fc63-2b3d-53e4-a12d-c0127bf01312
-- title:
--   Trace Integrality: one le f
-- statement:
--   The Trace Integrality construction uses the one le f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsCount.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsCount.lean#L55-L56

import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.one_le_f (D : D7) : 1 ≤ D.R.f := by sorry
