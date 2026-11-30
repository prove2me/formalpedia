-- Prove2me | Theorems.hex_5c.hex_9d.Thm_GlobalTheory_PDA_Model_mem_two
-- name    : GlobalTheory.PDA.Model.mem_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:10:27.633691+00:00
-- url     : https://prove2.me/theorems/5c9dc5c6-297a-5b65-84cc-28ce8e92e2a9
-- title:
--   Model: mem two
-- statement:
--   The Model construction uses the mem two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsStdOfInjective.lean#L143-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsStdOfInjective.lean#L143-L144

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}

theorem GlobalTheory.PDA.Model.mem_two (x : ZMod 4) : x ∈ Ideal.span {(2 : ZMod 4)} ↔ x = 0 ∨ x = 2 := by sorry
