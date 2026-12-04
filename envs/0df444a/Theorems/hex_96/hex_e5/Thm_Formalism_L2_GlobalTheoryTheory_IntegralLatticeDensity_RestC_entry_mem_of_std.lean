-- Prove2me | Theorems.hex_96.hex_e5.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_entry_mem_of_std
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.entry_mem_of_std
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:35.901289+00:00
-- url     : https://prove2.me/theorems/96e50a50-cece-51d6-b760-cf6bcf00b00c
-- title:
--   Rest C: entry mem of std
-- statement:
--   The Rest C construction uses the entry mem of std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/NormNatCoprime.lean#L184-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/NormNatCoprime.lean#L184-L200

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.entry_mem_of_std {N : ℕ} {M : Matrix (Fin N) (Fin N) D.host.E}
    (hM : ∀ v ∈ Formalism.MainNotions.StandardLatticesGL3.stdL D N, M.mulVec v ∈ Formalism.MainNotions.StandardLatticesGL3.stdL D N) (i j : Fin N) :
    M i j ∈ (1 : IdE D) := by sorry
