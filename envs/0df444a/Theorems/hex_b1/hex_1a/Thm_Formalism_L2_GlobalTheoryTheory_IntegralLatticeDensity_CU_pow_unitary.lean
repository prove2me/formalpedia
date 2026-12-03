-- Prove2me | Theorems.hex_b1.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_pow_unitary
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.pow_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:48:13.087463+00:00
-- url     : https://prove2.me/theorems/b11a7b2d-dd60-5d03-9453-7e4a246f7e06
-- title:
--   CU: pow unitary
-- statement:
--   The CU construction uses the pow unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThIndep.lean#L177-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThIndep.lean#L177-L227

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.pow_unitary {𝔞 : IdE D} (ha : N1 D 𝔞) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ z : D.host.E, z * D.host.conj z = 1 ∧
      𝔞 ^ k = Submodule.span (𝓞 D.host.E) {z} := by sorry
