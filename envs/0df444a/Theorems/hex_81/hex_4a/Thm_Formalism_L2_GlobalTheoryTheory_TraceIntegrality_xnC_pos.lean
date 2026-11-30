-- Prove2me | Theorems.hex_81.hex_4a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_xnC_pos
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.xnC_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:16:59.433172+00:00
-- url     : https://prove2.me/theorems/814a82cc-faa7-5d0a-ae36-f725264e7284
-- title:
--   Trace Integrality: xn C pos
-- statement:
--   The Trace Integrality construction uses the xn C pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/InitMinorIdEqLpMinor.lean#L188-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/InitMinorIdEqLpMinor.lean#L188-L195

import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
import Definitions.hex_0a.hex_cf.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_XiNorm
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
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
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.xnC_pos (M : ℕ) (mm : ℕ → ℕ) : 0 < Formalism.BranchingDeterminantCap.xnC M mm M := by sorry
