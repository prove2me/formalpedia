-- Prove2me | Theorems.hex_8b.hex_3e.Thm_LateralTheory_DivDb_RepPf_mul_T
-- name    : LateralTheory.DivDb.RepPf.mul_T
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:48:43.311132+00:00
-- url     : https://prove2.me/theorems/8b3ece5e-6b41-5b1a-ba66-6b03b6b81e72
-- title:
--   Rep Pf: mul T
-- statement:
--   The Rep Pf construction uses the mul T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean#L160-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean#L160-L163

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {E : Fin n → Fin n → Mat C N}

theorem LateralTheory.DivDb.RepPf.mul_T (M : Mat C N) (w : Fin N → C) (x : Fin N) (j : Fin n) :
    (M * T E w) x j = ((M * E j (bb E j)) *ᵥ w) x := by sorry
