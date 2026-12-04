-- Prove2me | Theorems.hex_ca.hex_81.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_posFrame_of_std
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.posFrame_of_std
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:19:13.636997+00:00
-- url     : https://prove2.me/theorems/ca81737b-0ecc-58bf-b221-ef061f6232f3
-- title:
--   Col Val S: pos Frame of std
-- statement:
--   The Col Val S construction uses the pos Frame of std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColValOfTiedSOfRest.lean#L22-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColValOfTiedSOfRest.lean#L22-L39

import Definitions.hex_e3.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_ClassesLevelZeroNonempty
import Definitions.hex_95.hex_5c.Def_Formalism_LocalToGlobal_GlobalTheory_ColValOfTiedSOfRest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.ColValS.posFrame_of_std (D : D7) (h : Formalism.L2.Herm.IsStd (D.sp.X 0)) : PosFrame D := by sorry
