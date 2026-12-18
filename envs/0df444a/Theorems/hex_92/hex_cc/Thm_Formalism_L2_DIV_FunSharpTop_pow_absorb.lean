-- Prove2me | Theorems.hex_92.hex_cc.Thm_Formalism_L2_DIV_FunSharpTop_pow_absorb
-- name    : Formalism.L2.DIV.FunSharpTop.pow_absorb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:31:04.640984+00:00
-- url     : https://prove2.me/theorems/92cc03d7-62af-5d38-a7f4-a9e6580fb16f
-- title:
--   Fun Sharp Top: pow absorb
-- statement:
--   The Fun Sharp Top construction uses the pow absorb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/FunTop.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/FunTop.lean#L14-L28

import Definitions.hex_9a.hex_4c.Def_Formalism_LocalToGlobal_TieTwRecOf
import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Definitions.hex_ce.hex_23.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_MidExp
import Definitions.hex_1e.hex_a8.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_PointB
import Definitions.hex_ef.hex_e6.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_FunTop
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e1.hex_d5.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_pow_absorb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.Pk Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Cx Formalism.L2.Top3 Formalism.L2.Top4 Formalism.L2.RowDataTransport Formalism.L2.DIV.Arith4S
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.FunSharpTop

theorem Formalism.L2.DIV.FunSharpTop.pow_absorb (x B l CH : ℝ) (hx : 56 ≤ x) (hB : 1 ≤ B) (hl : l ≤ 4 * B) :
    x ^ CH * B + 14 * l ≤ x ^ (max CH 1 + 1) * B := by sorry
