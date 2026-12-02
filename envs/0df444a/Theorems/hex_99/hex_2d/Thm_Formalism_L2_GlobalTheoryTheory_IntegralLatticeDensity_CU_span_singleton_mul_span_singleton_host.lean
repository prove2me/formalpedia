-- Prove2me | Theorems.hex_99.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_span_singleton_mul_span_singleton_host
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.span_singleton_mul_span_singleton_host
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:44:19.663206+00:00
-- url     : https://prove2.me/theorems/992d9c83-68c8-5d5a-bb6f-e90f06e78424
-- title:
--   CU: span singleton mul span singleton host
-- statement:
--   The CU construction uses the span singleton mul span singleton host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThIndep.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThIndep.lean#L151-L154

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.span_singleton_mul_span_singleton_host (a b : D.host.E) :
    Submodule.span (𝓞 D.host.E) {a} * Submodule.span (𝓞 D.host.E) {b} =
      Submodule.span (𝓞 D.host.E) {a * b} := by sorry
