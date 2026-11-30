-- Prove2me | Theorems.hex_9a.hex_b6.Thm_GlobalTheory_PlaceProj_red_eq_zero
-- name    : GlobalTheory.PlaceProj.red_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:16.406132+00:00
-- url     : https://prove2.me/theorems/9ab61556-fb47-55c1-85ea-3a3ecd76dbd7
-- title:
--   Place Proj: red eq zero
-- statement:
--   The Place Proj construction uses the red eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L310-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L310-L311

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
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]

theorem GlobalTheory.PlaceProj.red_eq_zero {ψ : O →+* C} (hψ : ∀ x, V.Ge 0 (ψ x)) (x : O) :
    red ψ hψ x = 0 ↔ V.MM (ψ x) := by sorry
