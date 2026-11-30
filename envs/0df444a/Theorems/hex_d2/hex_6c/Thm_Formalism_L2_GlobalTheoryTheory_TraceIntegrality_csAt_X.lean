-- Prove2me | Theorems.hex_d2.hex_6c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_csAt_X
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.csAt_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:44.99284+00:00
-- url     : https://prove2.me/theorems/d26c5e22-edf4-5972-9625-d8d3ce7d2c6a
-- title:
--   Trace Integrality: cs At X
-- statement:
--   The Trace Integrality construction uses the cs At X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L139-L140

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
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
open Matrix
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.csAt_X (D : D7) (i : ℕ) (hi : i ≤ D.R.m) : CSAt (D.sp.X i) := by sorry
