-- Prove2me | Theorems.hex_b3.hex_c3.Thm_GlobalTheory_PlaceProj_mm_l_mul
-- name    : GlobalTheory.PlaceProj.mm_l_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:11:47.885556+00:00
-- url     : https://prove2.me/theorems/b3c34598-7d08-49cc-bcaa-e387770dab51
-- title:
--   Place Proj: mm l mul
-- statement:
--   The Place Proj construction uses the mm l mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L41-L42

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

theorem GlobalTheory.PlaceProj.mm_l_mul {a : C} (ha : V.Ge 0 a) : V.MM ((V.l : C) * a) := by sorry
