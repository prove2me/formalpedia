-- Prove2me | Theorems.hex_55.hex_b8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_host_star
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.host_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:13.266881+00:00
-- url     : https://prove2.me/theorems/55b80dee-5599-5330-843f-08cb30332505
-- title:
--   Trace Integrality: host star
-- statement:
--   The Trace Integrality construction uses the host star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L136-L137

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.host_star (D : D7) (φ : D.host.E →+* ℂ) (a : D.host.E) : φ (star a) = star (φ a) := by sorry
