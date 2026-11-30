-- Prove2me | Theorems.hex_59.hex_6e.Thm_GlobalTheory_PlaceProj_IsLim_comm
-- name    : GlobalTheory.PlaceProj.IsLim.comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:15:49.762317+00:00
-- url     : https://prove2.me/theorems/596ecaff-5b10-530a-be3f-ce34248cef9d
-- title:
--   Is Lim: comm
-- statement:
--   The Is Lim construction uses the comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L454-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L454-L464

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
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n : Type} [Fintype n] [DecidableEq n]
variable {ρ : O →+* Matrix n n C} {a : ℕ → O} {M : Matrix n n C}

theorem GlobalTheory.PlaceProj.IsLim.comm (h : IsLim V ρ a M) (hρ : ∀ x i j, V.Ge 0 (ρ x i j)) (x : O) (v : n → C) :
    M *ᵥ (ρ x *ᵥ v) = ρ x *ᵥ (M *ᵥ v) := by sorry
