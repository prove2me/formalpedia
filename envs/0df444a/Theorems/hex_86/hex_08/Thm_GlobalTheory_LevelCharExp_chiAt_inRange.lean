-- Prove2me | Theorems.hex_86.hex_08.Thm_GlobalTheory_LevelCharExp_chiAt_inRange
-- name    : GlobalTheory.LevelCharExp.chiAt_inRange
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:48:50.654712+00:00
-- url     : https://prove2.me/theorems/8608cc97-7e01-597f-a1f9-12072ed2518c
-- title:
--   Level Char Exp: chi At in Range
-- statement:
--   The Level Char Exp construction uses the chi At in Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterAtSmallPlace.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterAtSmallPlace.lean#L68-L73

import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_3b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtSmallPlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
set_option autoImplicit false
open GlobalTheory GlobalTheory.LevelCharExp

theorem GlobalTheory.LevelCharExp.chiAt_inRange : InRange fun _ _ _ _ p j P _ w => SmallAt p j P w → ChiAt p j w := by sorry
