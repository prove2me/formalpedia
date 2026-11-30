-- Prove2me | Theorems.hex_63.hex_47.Thm_GlobalTheory_PlaceProj_not_mm_of_v
-- name    : GlobalTheory.PlaceProj.not_mm_of_v
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:14.409645+00:00
-- url     : https://prove2.me/theorems/6347647e-b359-5f31-be9e-a39d9523fe9d
-- title:
--   Place Proj: not mm of v
-- statement:
--   The Place Proj construction uses the not mm of v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L50-L51

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C}

theorem GlobalTheory.PlaceProj.not_mm_of_v {a : C} (h : V.v a = 0) : ¬ V.MM a := by sorry
