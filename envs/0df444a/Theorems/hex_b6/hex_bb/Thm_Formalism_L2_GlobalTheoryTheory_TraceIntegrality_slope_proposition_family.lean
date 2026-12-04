-- Prove2me | Theorems.hex_b6.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_slope_proposition_family
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.slope_proposition_family
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:59:22.137579+00:00
-- url     : https://prove2.me/theorems/b6bb8639-8e67-5c40-b304-700e440e2af0
-- title:
--   Trace Integrality: slope proposition family
-- statement:
--   The Trace Integrality construction uses the slope proposition family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/LowerSlopeInequalityFamily.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/LowerSlopeInequalityFamily.lean#L17-L18

import Definitions.hex_2d.hex_11.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColumnLatticeExactSlope
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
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
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.slope_proposition_family {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : ConclusionF5 Fm := by sorry
