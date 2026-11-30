-- Prove2me | Theorems.hex_6f.hex_4d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_mulVec_col
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN.mulVec_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:53:40.363511+00:00
-- url     : https://prove2.me/theorems/6f4de7b3-05c4-4445-91e1-19566624a772
-- title:
--   DN: mul Vec col
-- statement:
--   The DN construction uses the mul Vec col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DeterminantNormOneOfUnitDisc.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DeterminantNormOneOfUnitDisc.lean#L17-L22

import Mathlib
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Matrix
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN.mulVec_col {N : ℕ} (A U : Matrix (Fin N) (Fin N) D.host.E) (j : Fin N) :
    A *ᵥ (fun i => U i j) = fun i => (A * U) i j := by sorry
