-- Prove2me | Theorems.hex_77.hex_df.Thm_Formalism_GradedWeylDivisibility_peelDecomp
-- name    : Formalism.GradedWeylDivisibility.peelDecomp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:22:32.102799+00:00
-- url     : https://prove2.me/theorems/77df783e-c7cc-4f5e-a9a1-62244e3e6358
-- title:
--   Graded Weyl Divisibility: peel Decomp
-- statement:
--   The Graded Weyl Divisibility construction uses the peel Decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FinalC.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FinalC.lean#L30-L30

import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_c3.hex_4a.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_MinorExpLt
import Definitions.hex_5f.hex_c3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ColLexInitMinor
import Definitions.hex_02.hex_75.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ColumnLexBideterminant
import Definitions.hex_22.hex_00.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ColSums
import Definitions.hex_f3.hex_3f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SSYTPeel
import Definitions.hex_f2.hex_0f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SSYTExists
import Definitions.hex_58.hex_17.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_CompDeg
import Definitions.hex_61.hex_92.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LeadComp
import Definitions.hex_e6.hex_6c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_PeelDecomp
import Definitions.hex_92.hex_76.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_PeelHomog
import Definitions.hex_cf.hex_eb.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_PeelLead
import Definitions.hex_cf.hex_d3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_EvalDeg
import Definitions.hex_d9.hex_5b.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_PeelDegBound
import Definitions.hex_8d.hex_a2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TwoColumn
import Definitions.hex_5d.hex_e8.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LeadInterlaced
import Definitions.hex_0d.hex_42.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SMSAssembly
import Definitions.hex_0a.hex_6e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_StandardMonomialSpanOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GradedWeylDivisibility

theorem Formalism.GradedWeylDivisibility.peelDecomp : PeelDecomp := by sorry
