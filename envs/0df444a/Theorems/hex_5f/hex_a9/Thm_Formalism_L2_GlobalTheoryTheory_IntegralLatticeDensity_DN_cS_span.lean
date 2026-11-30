-- Prove2me | Theorems.hex_5f.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_cS_span
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN.cS_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:48:38.379265+00:00
-- url     : https://prove2.me/theorems/5fa9519b-4c00-5771-8f28-5ae6c652f0e3
-- title:
--   DN: c S span
-- statement:
--   The DN construction uses the c S span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DeterminantNormOneOfUnitDisc.lean#L276-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DeterminantNormOneOfUnitDisc.lean#L276-L283

import Mathlib
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Theorems.hex_13.hex_ab.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_cS_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Matrix nonZeroDivisors
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN.cS_span (S : Set D.host.E) :
    CU.cS D (Submodule.span (𝓞 D.host.E) S) = Submodule.span (𝓞 D.host.E) (D.host.conj '' S) := by sorry
